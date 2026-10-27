use super::{Answer, Attempt, Backend, Error, Query, Result, Status, worker};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
    mpsc,
};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct Config {
    /// The Vigil executable, not an external solver CLI.
    pub worker: PathBuf,
    pub timeout: Duration,
    pub backends: Vec<Backend>,
}
impl Config {
    pub fn new(worker: impl Into<PathBuf>) -> Self {
        Self {
            worker: worker.into(),
            timeout: Duration::from_secs(30),
            backends: Backend::ALL.to_vec(),
        }
    }
}

pub struct Portfolio {
    config: Config,
}
impl Portfolio {
    pub fn new(config: Config) -> Result<Self> {
        if config.timeout.is_zero() || config.backends.is_empty() {
            return Err(Error(
                "a positive timeout and at least one backend are required".into(),
            ));
        }
        for (i, b) in config.backends.iter().enumerate() {
            if config.backends[..i].contains(b) {
                return Err(Error("duplicate portfolio backend".into()));
            }
        }
        Ok(Self { config })
    }

    /// First definite answer wins. Unknown / errors do not cancel other solvers.
    /// All launched children are killed/reaped before returning. Contradictory
    /// definite replies already completed during the race cause a hard error.
    pub fn check(&self, query: &Query) -> Result<Answer> {
        let timeout = u64::try_from(self.config.timeout.as_millis().max(1))
            .map_err(|_| Error("timeout too large".into()))?;
        let bytes = Arc::new(worker::encode(&query.wire, timeout)?);
        let cancelled = Arc::new(AtomicBool::new(false));
        let deadline = Instant::now()
            .checked_add(self.config.timeout)
            .ok_or_else(|| Error("timeout too large".into()))?;
        let attempts = thread::scope(|scope| {
            let (tx, rx) = mpsc::channel();
            for &backend in &self.config.backends {
                let tx = tx.clone();
                let bytes = bytes.clone();
                let cancelled = cancelled.clone();
                scope.spawn(move || {
                    let attempt = std::panic::catch_unwind(|| {
                        run(&self.config, backend, query, bytes, &cancelled, deadline)
                    })
                    .unwrap_or_else(|_| Attempt {
                        backend,
                        status: Status::Error,
                        version: String::new(),
                        diagnostic: "solver worker thread panicked".into(),
                        model: vec![],
                        elapsed: Duration::ZERO,
                        pid: None,
                    });
                    let _ = tx.send(attempt);
                });
            }
            drop(tx);
            let mut attempts = Vec::new();
            for attempt in rx {
                if attempt.status.is_definite() {
                    cancelled.store(true, Ordering::Release);
                }
                attempts.push(attempt);
            }
            attempts
        });
        select(attempts)
    }
}

fn select(attempts: Vec<Attempt>) -> Result<Answer> {
    let winner = attempts.iter().find(|a| a.status.is_definite());
    if let Some(winner) = winner
        && attempts
            .iter()
            .any(|a| a.status.is_definite() && a.status != winner.status)
    {
        return Err(Error(
            "solver disagreement: SAT and UNSAT for the same query".into(),
        ));
    }
    Ok(Answer {
        status: winner.map_or(Status::Unknown, |a| a.status),
        winner: winner.map(|a| a.backend),
        model: winner.map_or_else(Vec::new, |a| a.model.clone()),
        attempts,
    })
}

struct ReapedChild(Child);
impl Drop for ReapedChild {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = kill(&mut self.0);
        }
    }
}

fn kill(child: &mut Child) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        // Each worker is a newly created process-group leader; only its group is targeted.
        let result = unsafe { libc::kill(-(child.id() as libc::pid_t), libc::SIGKILL) };
        if result != 0 {
            let error = std::io::Error::last_os_error();
            if error.raw_os_error() != Some(libc::ESRCH) {
                child.kill()?;
            }
        }
    }
    #[cfg(not(unix))]
    child.kill()?;
    child.wait().map(|_| ())
}

fn read_bounded(mut pipe: impl Read, limit: u64) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut buffer = [0u8; 8192];
    let mut overflow = false;
    loop {
        let n = pipe.read(&mut buffer)?;
        if n == 0 {
            break;
        }
        if bytes.len() as u64 + n as u64 <= limit {
            bytes.extend_from_slice(&buffer[..n]);
        } else {
            overflow = true;
        }
    }
    if overflow {
        Err(std::io::Error::other("worker output limit exceeded"))
    } else {
        Ok(bytes)
    }
}

fn run(
    config: &Config,
    backend: Backend,
    query: &Query,
    bytes: Arc<Vec<u8>>,
    cancelled: &AtomicBool,
    deadline: Instant,
) -> Attempt {
    let started = Instant::now();
    let mut attempt = Attempt {
        backend,
        status: Status::Error,
        version: String::new(),
        diagnostic: String::new(),
        model: vec![],
        elapsed: Duration::ZERO,
        pid: None,
    };
    let result = (|| -> Result<()> {
        let mut command = Command::new(&config.worker);
        command
            .args(["--solver-worker", backend.name()])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        #[cfg(unix)]
        command.process_group(0);
        let mut child = ReapedChild(
            command
                .spawn()
                .map_err(|e| Error(format!("cannot start {}: {e}", config.worker.display())))?,
        );
        attempt.pid = Some(child.0.id());
        let mut stdin = child.0.stdin.take().unwrap();
        let stdout = child.0.stdout.take().unwrap();
        let stderr = child.0.stderr.take().unwrap();
        let writer = thread::spawn(move || stdin.write_all(&bytes));
        let reader = thread::spawn(move || read_bounded(stdout, worker::MAX_MESSAGE));
        let errors = thread::spawn(move || read_bounded(stderr, 1024 * 1024));
        let status = loop {
            // Consume completed results before cancellation so simultaneous
            // contradictory replies cannot be silently discarded.
            match child.0.try_wait() {
                Ok(Some(status)) => break Some(status),
                Err(error) => {
                    attempt.diagnostic = format!("worker wait failed: {error}");
                    kill(&mut child.0).map_err(|e| Error(e.to_string()))?;
                    break None;
                }
                Ok(None) => {}
            }
            if cancelled.load(Ordering::Acquire) || Instant::now() >= deadline {
                attempt.status = if cancelled.load(Ordering::Acquire) {
                    Status::Cancelled
                } else {
                    Status::Timeout
                };
                kill(&mut child.0).map_err(|e| Error(e.to_string()))?;
                break None;
            }
            thread::sleep(Duration::from_millis(2));
        };
        let written = writer
            .join()
            .map_err(|_| Error("worker writer panicked".into()))?;
        let output = reader
            .join()
            .map_err(|_| Error("worker reader panicked".into()))?;
        let errors = errors
            .join()
            .map_err(|_| Error("worker diagnostic reader panicked".into()))?;
        if let Ok(errors) = errors {
            attempt
                .diagnostic
                .push_str(&String::from_utf8_lossy(&errors));
        }
        if let Some(status) = status {
            if !status.success() {
                return Err(Error(format!(
                    "worker exited with {status}: {}",
                    attempt.diagnostic
                )));
            }
            written.map_err(|e| Error(format!("worker input: {e}")))?;
            let output = output.map_err(|e| Error(e.to_string()))?;
            let (status, model, reason, version) = worker::decode(&output, &query.wire)?;
            attempt.status = status;
            attempt.model = model;
            attempt.version = version;
            if !reason.is_empty() {
                attempt.diagnostic.push_str(&reason);
            }
        }
        Ok(())
    })();
    if let Err(error) = result {
        attempt.status = Status::Error;
        attempt.diagnostic = error.to_string();
    }
    attempt.elapsed = started.elapsed();
    attempt
}

#[cfg(test)]
mod tests {
    use super::*;
    fn attempt(status: Status) -> Attempt {
        Attempt {
            backend: Backend::Z3,
            status,
            version: String::new(),
            diagnostic: String::new(),
            model: vec![],
            elapsed: Duration::ZERO,
            pid: None,
        }
    }
    #[test]
    fn contradictory_answers_are_errors_and_nonanswers_do_not_veto() {
        assert!(select(vec![attempt(Status::Sat), attempt(Status::Unsat)]).is_err());
        assert_eq!(
            select(vec![
                attempt(Status::Unknown),
                attempt(Status::Error),
                attempt(Status::Unsat)
            ])
            .unwrap()
            .status,
            Status::Unsat
        );
        assert_eq!(
            select(vec![attempt(Status::Timeout), attempt(Status::Error)])
                .unwrap()
                .status,
            Status::Unknown
        );
    }
}
