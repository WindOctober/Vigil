use super::{
    Answer, Attempt, Backend, Error, Query, RSS_LIMIT_DIAGNOSTIC, Result, SolverCache, Status,
    worker,
};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicUsize, Ordering},
    mpsc,
};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(unix)]
mod pool;
#[cfg(unix)]
use pool::WorkerPool;

const DEFAULT_MAX_WORKER_RSS_BYTES: u64 = 4096 * 1024 * 1024;
const DEFAULT_RECYCLE_WORKER_RSS_BYTES: u64 = 1024 * 1024 * 1024;

#[derive(Clone, Debug)]
pub struct Config {
    /// The Vigil executable, not an external solver CLI.
    pub worker: PathBuf,
    pub timeout: Duration,
    pub backends: Vec<Backend>,
    /// Use framed, reusable processes on Unix; disable for legacy one-shot workers.
    pub persistent_workers: bool,
    /// Brief lead-backend head-start before launching secondary backends on multi-backend portfolios.
    pub head_start: Duration,
    /// Per-worker RSS cap in bytes (0 disables). Exceeding it kills only the worker and returns Unknown.
    pub max_worker_rss_bytes: u64,
    /// Recycle idle pooled workers whose RSS exceeds this threshold in bytes (0 disables).
    pub recycle_worker_rss_bytes: u64,
}
impl Config {
    pub fn new(worker: impl Into<PathBuf>) -> Self {
        let max_worker_rss_bytes = std::env::var("VIGIL_SOLVER_MAX_RSS_MB")
            .ok()
            .and_then(|v| v.parse::<u64>().ok())
            .map_or(DEFAULT_MAX_WORKER_RSS_BYTES, |mb| {
                mb.saturating_mul(1024 * 1024)
            });
        let recycle_worker_rss_bytes = if max_worker_rss_bytes == 0 {
            DEFAULT_RECYCLE_WORKER_RSS_BYTES
        } else {
            DEFAULT_RECYCLE_WORKER_RSS_BYTES.min(max_worker_rss_bytes / 2)
        };
        Self {
            worker: worker.into(),
            timeout: Duration::from_secs(30),
            backends: Backend::ALL.to_vec(),
            persistent_workers: true,
            head_start: Duration::from_millis(50),
            max_worker_rss_bytes,
            recycle_worker_rss_bytes,
        }
    }
}

#[derive(Clone, Copy)]
struct BatchSlot<'a> {
    index: usize,
    limit: &'a AtomicUsize,
}
impl BatchSlot<'_> {
    fn cancelled(self) -> bool {
        self.index >= self.limit.load(Ordering::Acquire)
    }
}

#[derive(Clone)]
pub struct Portfolio {
    #[cfg(unix)]
    pool: Option<Arc<WorkerPool>>,
    cache: Option<Arc<SolverCache>>,
    config: Config,
    inspection: Option<PathBuf>,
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
        Ok(Self {
            #[cfg(unix)]
            pool: config
                .persistent_workers
                .then(|| Arc::new(WorkerPool::new(Self::max_parallel()))),
            config,
            inspection: None,
            cache: None,
        })
    }

    pub fn with_cache(&self, cache: Arc<SolverCache>) -> Self {
        Self {
            cache: Some(cache),
            ..self.clone()
        }
    }

    /// Bypass all verdict and model caches, including those supplied by a caller.
    pub fn uncached(&self) -> Self {
        Self {
            cache: None,
            ..self.clone()
        }
    }

    /// Diagnostics are host-owned artifacts, never inputs to a solver verdict.
    pub fn inspecting(&self, path: PathBuf) -> Self {
        Self {
            inspection: Some(path),
            ..self.clone()
        }
    }

    fn inspect(
        &self,
        query: &Query,
        label: &'static str,
        status: Status,
    ) -> Result<Option<PathBuf>> {
        let Some(dir) = &self.inspection else {
            return Ok(None);
        };
        std::fs::create_dir_all(dir).map_err(|e| Error(e.to_string()))?;
        let mut file = tempfile::Builder::new()
            .prefix(label)
            .suffix(".smt2")
            .tempfile_in(dir)
            .map_err(|e| Error(e.to_string()))?;
        writeln!(
            file,
            "; native verdict: {status:?}; timeout: {} ms",
            self.timeout().as_millis()
        )
        .map_err(|e| Error(e.to_string()))?;
        query
            .write_smt2(file.as_file_mut())
            .map_err(|e| Error(e.to_string()))?;
        let (_, path) = file.keep().map_err(|e| Error(e.to_string()))?;
        Ok(Some(path))
    }

    pub(crate) fn short(&self, limit: Duration) -> Self {
        let mut config = self.config.clone();
        config.timeout = config.timeout.min(limit);
        Self {
            config,
            ..self.clone()
        }
    }
    pub(crate) fn timeout(&self) -> Duration {
        self.config.timeout
    }

    fn effective_head_start(&self) -> Duration {
        if self.config.backends.len() <= 1
            || self.config.head_start.is_zero()
            || self.config.timeout < Duration::from_millis(500)
        {
            Duration::ZERO
        } else {
            self.config.head_start.min(self.config.timeout / 4)
        }
    }

    /// First definite answer wins. Unknown / errors do not cancel other solvers.
    /// Unfinished workers are killed/reaped before returning. Contradictory
    /// definite replies already completed during the race cause a hard error.
    pub fn check(&self, query: &Query) -> Result<Answer> {
        self.recorded(query, "proof-")
    }

    pub(crate) fn recorded(&self, query: &Query, label: &'static str) -> Result<Answer> {
        let mut answer = self.solve(query, None)?;
        answer.smt2 = self.inspect(query, label, answer.status)?;
        Ok(answer)
    }

    pub(crate) fn max_parallel() -> usize {
        std::env::var("VIGIL_PARALLEL_QUERIES")
            .ok()
            .and_then(|v| v.parse::<i64>().ok())
            .map(|n| n.clamp(1, 16) as usize)
            .unwrap_or_else(|| {
                (thread::available_parallelism().map_or(1, usize::from) / 3).clamp(1, 4)
            })
    }

    pub(crate) fn check_batch(
        &self,
        queries: &[Query],
        label: &'static str,
        stop_on: impl Fn(Status) -> bool + Sync,
    ) -> Result<Vec<Option<Answer>>> {
        self.batch(queries, label, stop_on, false)
    }

    pub(crate) fn check_wave_ordered(
        &self,
        queries: &[Query],
        label: &'static str,
        stop_on: impl Fn(Status) -> bool + Sync,
    ) -> Result<Vec<Option<Answer>>> {
        self.batch(queries, label, stop_on, true)
    }

    fn batch(
        &self,
        queries: &[Query],
        label: &'static str,
        stop_on: impl Fn(Status) -> bool + Sync,
        ordered: bool,
    ) -> Result<Vec<Option<Answer>>> {
        let workers = Self::max_parallel().min(queries.len());
        if workers <= 1 {
            let mut results = vec![None; queries.len()];
            for (slot, q) in results.iter_mut().zip(queries) {
                let a = self.recorded(q, label)?;
                let stop = stop_on(a.status);
                *slot = Some(a);
                if stop {
                    break;
                }
            }
            return Ok(results);
        }
        let next = AtomicUsize::new(0);
        // Exclusive upper bound: zero cancels everyone; i+1 preserves the prefix through i.
        let limit = AtomicUsize::new(queries.len());
        let work = || {
            let mut done = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let slot = BatchSlot {
                    index: i,
                    limit: &limit,
                };
                if slot.cancelled() {
                    break;
                }
                let q = &queries[i];
                let stop = || {
                    limit.fetch_min(if ordered { i + 1 } else { 0 }, Ordering::AcqRel);
                };
                let result = self.solve(q, Some(slot)).and_then(|mut a| {
                    if a.status == Status::Cancelled {
                        return Ok(None);
                    }
                    if stop_on(a.status) {
                        stop();
                    }
                    a.smt2 = self.inspect(q, label, a.status)?;
                    Ok(Some(a))
                });
                if result.is_err() {
                    stop();
                }
                done.push((i, result));
            }
            done
        };
        let mut slots = vec![Ok(None); queries.len()];
        thread::scope(|s| {
            let threads: Vec<_> = (0..workers).map(|_| s.spawn(work)).collect();
            for t in threads {
                for (i, result) in t.join().expect("batch worker panicked") {
                    slots[i] = result;
                }
            }
        });
        // Collection in input order also propagates the lowest-index error.
        // Never suppress an observed solver disagreement, even above a stop.
        slots.into_iter().collect()
    }

    fn solve(&self, query: &Query, slot: Option<BatchSlot<'_>>) -> Result<Answer> {
        let decision = |status, model| {
            Ok(Answer {
                smt2: None,
                status,
                winner: None,
                attempts: vec![],
                model,
            })
        };
        if query.is_false() {
            return decision(Status::Unsat, vec![]);
        }
        if slot.is_some_and(BatchSlot::cancelled) {
            return decision(Status::Cancelled, vec![]);
        }
        let timeout = u64::try_from(self.config.timeout.as_millis().max(1))
            .map_err(|_| Error("timeout too large".into()))?;
        let (cache_key, observed_key) = self
            .cache
            .as_ref()
            .map(|_| query.digests())
            .map_or((None, None), |(a, o)| (Some(a), o));
        if let (Some(cache), Some(key)) = (&self.cache, cache_key)
            && let Some((status, model)) = cache.get_for_query(&key, observed_key.as_ref(), timeout)
            && (status != Status::Sat
                || observed_key.is_none()
                || model.len() == query.wire.observations.len())
        {
            return decision(status, model);
        }
        let bytes = Arc::new(worker::encode(&query.wire, timeout)?);
        if slot.is_some_and(BatchSlot::cancelled) {
            return decision(Status::Cancelled, vec![]);
        }
        let cancelled = Arc::new(AtomicBool::new(false));
        let deadline = Instant::now()
            .checked_add(self.config.timeout)
            .ok_or_else(|| Error("timeout too large".into()))?;
        let attempts = thread::scope(|scope| {
            let (tx, rx) = mpsc::channel();
            let spawn_backend = |backend: Backend| {
                let tx = tx.clone();
                let bytes = bytes.clone();
                let cancelled = cancelled.clone();
                scope.spawn(move || {
                    let attempt = std::panic::catch_unwind(|| {
                        run(self, backend, query, bytes, &cancelled, slot, deadline)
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
            };
            let mut attempts = Vec::with_capacity(self.config.backends.len());
            let head_start = self.effective_head_start();
            if !head_start.is_zero() {
                spawn_backend(self.config.backends[0]);
                let launch_rest = match rx.recv_timeout(head_start) {
                    Ok(attempt) => {
                        let definite = attempt.status.is_definite();
                        attempts.push(attempt);
                        if definite {
                            cancelled.store(true, Ordering::Release);
                        }
                        !definite
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => true,
                    Err(mpsc::RecvTimeoutError::Disconnected) => false,
                };
                if launch_rest
                    && !slot.is_some_and(BatchSlot::cancelled)
                    && Instant::now() < deadline
                {
                    for &backend in &self.config.backends[1..] {
                        spawn_backend(backend);
                    }
                }
            } else {
                for &backend in &self.config.backends {
                    spawn_backend(backend);
                }
            }
            drop(tx);
            for attempt in rx {
                if attempt.status.is_definite() {
                    cancelled.store(true, Ordering::Release);
                }
                attempts.push(attempt);
            }
            attempts
        });
        let mut answer = select(attempts)?;
        if !answer.status.is_definite() && slot.is_some_and(BatchSlot::cancelled) {
            answer.status = Status::Cancelled;
        }
        if let (Some(cache), Some(key)) = (&self.cache, cache_key) {
            if answer.status.is_definite() {
                cache.insert(key, answer.status)?;
                if answer.status == Status::Sat
                    && let Some(obs) = observed_key
                    && answer.model.len() == query.wire.observations.len()
                {
                    cache.insert_model(obs, answer.model.clone());
                }
            } else if answer.status == Status::Unknown
                && !answer.memory_limited()
                && !slot.is_some_and(BatchSlot::cancelled)
                && answer.attempts.len() == self.config.backends.len()
                && answer
                    .attempts
                    .iter()
                    .all(|a| matches!(a.status, Status::Unknown | Status::Timeout))
            {
                cache.insert_unknown(key, timeout);
            }
        }
        Ok(answer)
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
        smt2: None,
        status: winner.map_or(Status::Unknown, |a| a.status),
        winner: winner.map(|a| a.backend),
        model: winner.map_or_else(Vec::new, |a| a.model.clone()),
        attempts,
    })
}

// Kill the group *before* reaping its leader, even if it is already a zombie.
// Once waited, however, its PID/PGID may be recycled: never signal it again.
struct ReapedChild {
    child: Child,
    reaped: bool,
}
impl ReapedChild {
    fn new(child: Child) -> Self {
        Self {
            child,
            reaped: false,
        }
    }
    fn try_wait(&mut self) -> std::io::Result<Option<std::process::ExitStatus>> {
        let status = self.child.try_wait()?;
        self.reaped = status.is_some();
        Ok(status)
    }
    fn kill(&mut self) -> std::io::Result<()> {
        kill(&mut self.child)?;
        self.reaped = true;
        Ok(())
    }
}
impl Drop for ReapedChild {
    fn drop(&mut self) {
        if !self.reaped {
            let _ = self.kill();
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
    portfolio: &Portfolio,
    backend: Backend,
    query: &Query,
    bytes: Arc<Vec<u8>>,
    cancelled: &AtomicBool,
    slot: Option<BatchSlot<'_>>,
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
        let config = &portfolio.config;
        #[cfg(unix)]
        if let Some(pool) = &portfolio.pool {
            return pool.run_pooled(
                &config.worker,
                query,
                &bytes,
                pool::Limits {
                    cancelled,
                    slot,
                    deadline,
                    max_rss_bytes: config.max_worker_rss_bytes,
                    recycle_rss_bytes: config.recycle_worker_rss_bytes,
                },
                &mut attempt,
            );
        }
        let mut command = Command::new(&config.worker);
        command
            .args(["--solver-worker", backend.name()])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        #[cfg(unix)]
        command.process_group(0);
        let mut child = ReapedChild::new(
            command
                .spawn()
                .map_err(|e| Error(format!("cannot start {}: {e}", config.worker.display())))?,
        );
        attempt.pid = Some(child.child.id());
        let mut stdin = child.child.stdin.take().unwrap();
        let stdout = child.child.stdout.take().unwrap();
        let stderr = child.child.stderr.take().unwrap();
        let writer = thread::spawn(move || stdin.write_all(&bytes));
        let reader = thread::spawn(move || read_bounded(stdout, worker::MAX_MESSAGE));
        let errors = thread::spawn(move || read_bounded(stderr, 1024 * 1024));
        let mut next_rss_check = Instant::now();
        let status = loop {
            // Consume completed results before cancellation so simultaneous
            // contradictory replies cannot be silently discarded.
            match child.try_wait() {
                Ok(Some(status)) => break Some(status),
                Err(error) => {
                    attempt.diagnostic = format!("worker wait failed: {error}");
                    child.kill()?;
                    break None;
                }
                Ok(None) => {}
            }
            let abort = cancelled.load(Ordering::Acquire) || slot.is_some_and(BatchSlot::cancelled);
            if abort || Instant::now() >= deadline {
                attempt.status = if abort {
                    Status::Cancelled
                } else {
                    Status::Timeout
                };
                child.kill()?;
                break None;
            }
            #[cfg(unix)]
            if config.max_worker_rss_bytes > 0 && Instant::now() >= next_rss_check {
                next_rss_check = Instant::now() + Duration::from_millis(50);
                if pool::process_rss_bytes(child.child.id())
                    .is_some_and(|rss| rss > config.max_worker_rss_bytes)
                {
                    attempt.status = Status::Unknown;
                    attempt.diagnostic = format!(
                        "{RSS_LIMIT_DIAGNOSTIC} ({} MiB)",
                        config.max_worker_rss_bytes / (1024 * 1024)
                    );
                    child.kill()?;
                    break None;
                }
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
    #[cfg(unix)]
    #[test]
    fn batch_cancels_and_reaps_but_ordered_wave_preserves_slower_prefix() {
        use crate::symbolic::formula::Formula;
        use bincode::Options;
        use std::{fs, os::unix::fs::PermissionsExt};
        // Never mutate process-wide environment in a multithreaded test runner.
        if Portfolio::max_parallel() < 2 {
            assert!(Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "solver::portfolio::tests::batch_cancels_and_reaps_but_ordered_wave_preserves_slower_prefix"])
                .env("VIGIL_PARALLEL_QUERIES", "2").status().unwrap().success());
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path();
        let worker = path.join("worker");
        fs::write(
            &worker,
            r#"#!/bin/sh
cd "$(dirname "$0")" || exit 1
cat >/dev/null
echo $$ > pid.tmp && mv pid.tmp pid
while test ! -f release; do sleep 0.01; done
cat sat.reply
"#,
        )
        .unwrap();
        fs::set_permissions(&worker, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(
            path.join("sat.reply"),
            bincode::DefaultOptions::new()
                .with_fixint_encoding()
                .serialize(&(2u32, Status::Sat, Vec::<String>::new(), "", "mock"))
                .unwrap(),
        )
        .unwrap();
        let mut cfg = Config::new(worker);
        cfg.persistent_workers = false;
        cfg.backends = vec![Backend::Z3];
        cfg.timeout = Duration::from_secs(5);
        let cache = Arc::new(SolverCache::new());
        let solver = Portfolio::new(cfg).unwrap().with_cache(cache.clone());
        let slow = Query::new(&[], &[]).unwrap();
        let fast = Query::new(&[Formula::default().boolean(false)], &[]).unwrap();
        let queries = [slow, fast];
        for ordered in [false, true] {
            let stop = |s| {
                if s == Status::Unsat {
                    let end = Instant::now() + Duration::from_secs(3);
                    while !path.join("pid").exists() {
                        assert!(Instant::now() < end, "prefix worker did not start");
                        thread::sleep(Duration::from_millis(2));
                    }
                    if ordered {
                        fs::write(path.join("release"), []).unwrap();
                    }
                }
                true
            };
            let answers = if ordered {
                solver.check_wave_ordered(&queries, "proof-", stop)
            } else {
                solver.check_batch(&queries, "proof-", stop)
            }
            .unwrap();
            assert_eq!(
                answers[0].as_ref().map(|a| a.status),
                ordered.then_some(Status::Sat)
            );
            assert_eq!(answers[1].as_ref().map(|a| a.status), Some(Status::Unsat));
            let pid = fs::read_to_string(path.join("pid"))
                .unwrap()
                .trim()
                .parse()
                .unwrap();
            assert_eq!(unsafe { libc::kill(pid, 0) }, -1);
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::ESRCH)
            );
            fs::remove_file(path.join("pid")).unwrap();
            assert_eq!(cache.stats().entries, usize::from(ordered));
        }
        let answers = solver.check_batch(&queries, "proof-", |_| false).unwrap();
        assert_eq!(
            answers
                .iter()
                .map(|a| a.as_ref().unwrap().status)
                .collect::<Vec<_>>(),
            [Status::Sat, Status::Unsat]
        );
        assert!(answers[0].as_ref().unwrap().attempts.is_empty());
        assert!(cache.stats().hits > 0);
    }
}

#[cfg(all(test, unix))]
mod pool_tests {
    use super::*;
    use bincode::Options;
    use std::{fs, os::unix::fs::PermissionsExt};

    // Standalone fixture: cargo test --lib does not build the Vigil CLI. The
    // integration tests separately run the real framed native solvers.
    fn fixture() -> (tempfile::TempDir, Portfolio) {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("worker");
        fs::write(
            &exe,
            r#"#!/usr/bin/env python3
import os, struct, sys, time
assert sys.argv[1] == '--solver-worker-pool'
os.chdir(os.path.dirname(__file__))
src, dst = sys.stdin.buffer, sys.stdout.buffer
while True:
    header = src.read(8)
    if not header: break
    size, = struct.unpack('<Q', header)
    assert len(src.read(size)) == size
    if os.path.exists('stall'):
        dst.write(b'\x08'); dst.flush()
        open('waiting', 'w').close()
        time.sleep(60)
    reply = open('reply', 'rb').read()
    dst.write(struct.pack('<Q', len(reply)) + reply); dst.flush()
"#,
        )
        .unwrap();
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o700)).unwrap();
        let mut cfg = Config::new(exe);
        cfg.backends = vec![Backend::Z3];
        cfg.timeout = Duration::from_secs(5);
        set_reply(&dir, Status::Sat);
        (dir, Portfolio::new(cfg).unwrap())
    }
    fn set_reply(dir: &tempfile::TempDir, status: Status) {
        let bytes = bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .serialize(&(2u32, status, Vec::<String>::new(), "", "mock"))
            .unwrap();
        fs::write(dir.path().join("reply"), bytes).unwrap();
    }
    fn assert_reaped(pid: u32) {
        assert_eq!(unsafe { libc::kill(pid as i32, 0) }, -1);
        assert_eq!(
            std::io::Error::last_os_error().raw_os_error(),
            Some(libc::ESRCH)
        );
    }
    #[test]
    fn pool_reuses_one_pid_until_last_owner_and_reaps_on_drop() {
        let (_dir, p) = fixture();
        let q = Query::new(&[], &[]).unwrap();
        let mut pids = vec![];
        let derived = p
            .with_cache(Arc::new(SolverCache::new()))
            .short(Duration::from_secs(4))
            .uncached();
        for solver in [&p, &derived, &p, &derived, &p] {
            let answer = solver.check(&q).unwrap();
            assert_eq!(answer.winner, Some(Backend::Z3));
            pids.push(answer.attempts[0].pid.unwrap());
        }
        assert_eq!(pids, vec![pids[0]; 5]);
        drop(p);
        assert_eq!(unsafe { libc::kill(pids[0] as i32, 0) }, 0);
        drop(derived);
        assert_reaped(pids[0]);
    }
    #[test]
    fn partial_reply_timeout_is_reaped_then_larger_budget_retries() {
        let (dir, p) = fixture();
        let cached = p.with_cache(Arc::new(SolverCache::new()));
        let short = cached.short(Duration::from_millis(100));
        let q = Query::new(&[], &[]).unwrap();
        let pid = p.check(&q).unwrap().attempts[0].pid.unwrap();
        fs::write(dir.path().join("stall"), []).unwrap();
        let a = short.check(&q).unwrap();
        assert_eq!(a.attempts[0].status, Status::Timeout);
        assert_eq!(a.attempts[0].pid, Some(pid));
        assert_reaped(pid);
        assert!(short.check(&q).unwrap().attempts.is_empty());
        fs::remove_file(dir.path().join("stall")).unwrap();
        let a = cached.check(&q).unwrap();
        assert_eq!(a.status, Status::Sat);
        assert_ne!(a.attempts[0].pid.unwrap(), pid);
    }
    #[test]
    fn blocked_input_is_interruptible_on_both_sides_of_writer_threshold() {
        use crate::solver::query::{WireNode, WireQuery};
        use crate::symbolic::formula::Sort;
        let (_dir, p) = fixture();
        for size in [30_000, 1_000_000] {
            let q = Query {
                wire: WireQuery {
                    nodes: vec![(Sort::Bool, WireNode::Input("x".repeat(size)))],
                    assertions: vec![0],
                    observations: vec![],
                },
            };
            let healthy = p.check(&q).unwrap();
            assert_eq!(healthy.winner, Some(Backend::Z3));
            let pid = healthy.attempts[0].pid.unwrap();
            assert_eq!(unsafe { libc::kill(pid as i32, libc::SIGSTOP) }, 0);
            let a = p.short(Duration::from_millis(100)).check(&q).unwrap();
            assert_eq!(a.attempts[0].pid, Some(pid));
            assert_eq!(a.attempts[0].status, Status::Timeout);
            assert_reaped(pid);
        }
    }
    #[test]
    fn cached_unknown_is_scoped_and_invalid_replies_and_cancellation_never_seed_it() {
        let (dir, p) = fixture();
        let cache = Arc::new(SolverCache::new());
        let p = p.with_cache(cache.clone());
        let q = Query::new(&[], &[]).unwrap();
        let key = q.assertion_digest();
        fs::write(dir.path().join("stall"), []).unwrap();
        let limit = AtomicUsize::new(1);
        thread::scope(|s| {
            let t = s.spawn(|| {
                p.solve(
                    &q,
                    Some(BatchSlot {
                        index: 0,
                        limit: &limit,
                    }),
                )
                .unwrap()
            });
            let end = Instant::now() + Duration::from_secs(4);
            while !dir.path().join("waiting").exists() {
                assert!(Instant::now() < end);
                thread::sleep(Duration::from_millis(2));
            }
            limit.store(0, Ordering::Release);
            let a = t.join().unwrap();
            assert_eq!(a.status, Status::Cancelled);
            assert_eq!(a.attempts[0].status, Status::Cancelled);
            assert_reaped(a.attempts[0].pid.unwrap());
        });
        assert_eq!(cache.get_for_timeout(&key, 1), None);
        fs::remove_file(dir.path().join("stall")).unwrap();
        fs::write(dir.path().join("reply"), b"invalid").unwrap();
        let a = p.check(&q).unwrap();
        assert_eq!(a.status, Status::Unknown);
        assert_eq!(a.attempts[0].status, Status::Error);
        assert_reaped(a.attempts[0].pid.unwrap());
        assert_eq!(cache.get_for_timeout(&key, 1), None);
        let term = crate::symbolic::formula::Formula::default().bits(4, 9);
        let observed = Query::new(&[], &[term]).unwrap();
        set_reply(&dir, Status::Unknown);
        let a = p.check(&observed).unwrap();
        assert_eq!(a.attempts[0].status, Status::Unknown);
        let before = cache.stats();
        for query in [&observed, &q] {
            let hit = p.short(Duration::from_secs(1)).check(query).unwrap();
            assert_eq!(hit.status, Status::Unknown);
            assert!(hit.winner.is_none() && hit.attempts.is_empty() && hit.model.is_empty());
        }
        assert_eq!(cache.stats().hits, before.hits + 2);
        set_reply(&dir, Status::Sat);
        let replay = p.uncached().check(&q).unwrap();
        assert_eq!(replay.status, Status::Sat);
        assert_eq!(replay.attempts[0].pid, a.attempts[0].pid);
    }
}

#[cfg(all(test, unix))]
#[test]
#[ignore = "comparative wall-clock microbenchmark"]
fn bench_scoped_unknown_cache() {
    // Force a real hard timeout without relying on a native backend finding a
    // particular formula difficult. Both measurements use the same pooled mode.
    let tmp = tempfile::tempdir().unwrap();
    let exe = tmp.path().join("slow-worker");
    std::fs::write(&exe, "#!/bin/sh\nexec sleep 60\n").unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o700)).unwrap();
    let mut cfg = Config::new(exe);
    cfg.backends = vec![Backend::Z3];
    cfg.timeout = Duration::from_millis(10);
    let p = Portfolio::new(cfg).unwrap();
    let cached = p.with_cache(Arc::new(SolverCache::new()));
    let q = Query::new(&[], &[]).unwrap();
    let measure = |solver: &Portfolio, expected: usize| {
        let t = Instant::now();
        let mut attempts = 0;
        for _ in 0..100 {
            let a = solver.check(&q).unwrap();
            assert_eq!(a.status, Status::Unknown);
            assert!(a.attempts.iter().all(|x| x.status == Status::Timeout));
            attempts += a.attempts.len();
        }
        assert_eq!(attempts, expected);
        t.elapsed()
    };
    let raw = measure(&p, 100);
    let scoped = measure(&cached, 1);
    eprintln!(
        "100 repeated forced 10ms timeouts: uncached {raw:?}, negative cache {scoped:?}, {:.4}x",
        raw.as_secs_f64() / scoped.as_secs_f64()
    );
}
