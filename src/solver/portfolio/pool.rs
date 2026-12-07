use super::*;
use std::collections::HashMap;
use std::io::{self, ErrorKind};
use std::os::fd::AsRawFd;
use std::path::Path;
use std::process::{ChildStdin, ChildStdout};
use std::sync::{
    Mutex,
    atomic::{AtomicU64, Ordering},
};

const RSS_POLL_INTERVAL_MS: u64 = 50;

pub(super) fn process_rss_bytes(pid: u32) -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        let statm = std::fs::read_to_string(format!("/proc/{pid}/statm")).ok()?;
        let resident_pages: u64 = statm.split_whitespace().nth(1)?.parse().ok()?;
        let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if page_size <= 0 {
            return None;
        }
        resident_pages.checked_mul(page_size as u64)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pid;
        None
    }
}

struct RssGuard {
    pid: u32,
    limit: u64,
    started: Instant,
    next_check_ms: AtomicU64,
}

impl RssGuard {
    fn new(pid: u32, limit: u64) -> Self {
        Self {
            pid,
            limit,
            started: Instant::now(),
            next_check_ms: AtomicU64::new(0),
        }
    }

    fn check(&self) -> io::Result<()> {
        if self.limit == 0 {
            return Ok(());
        }
        let elapsed_ms = self.started.elapsed().as_millis() as u64;
        let due = self.next_check_ms.load(Ordering::Relaxed);
        if elapsed_ms < due {
            return Ok(());
        }
        if self
            .next_check_ms
            .compare_exchange(
                due,
                elapsed_ms.saturating_add(RSS_POLL_INTERVAL_MS),
                Ordering::Relaxed,
                Ordering::Relaxed,
            )
            .is_ok()
            && process_rss_bytes(self.pid).is_some_and(|rss| rss > self.limit)
        {
            return Err(ErrorKind::OutOfMemory.into());
        }
        Ok(())
    }
}

pub(super) struct WorkerPool {
    cap: usize,
    idle: Mutex<HashMap<Backend, Vec<IdleWorker>>>,
}

struct IdleWorker {
    child: ReapedChild,
    stdin: ChildStdin,
    stdout: ChildStdout,
}

impl IdleWorker {
    fn spawn(path: &Path, backend: Backend) -> io::Result<Self> {
        let mut child = ReapedChild::new(
            Command::new(path)
                .args(["--solver-worker-pool", backend.name()])
                .process_group(0)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()?,
        );
        let stdin = child.child.stdin.take().unwrap();
        let stdout = child.child.stdout.take().unwrap();
        for fd in [stdin.as_raw_fd(), stdout.as_raw_fd()] {
            // These are our newly-created, exclusively owned pipe ends.
            let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
            if flags < 0 || unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0
            {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(Self {
            child,
            stdin,
            stdout,
        })
    }
}

#[derive(Clone, Copy)]
pub(super) struct Limits<'a> {
    pub cancelled: &'a AtomicBool,
    pub slot: Option<BatchSlot<'a>>,
    pub deadline: Instant,
    pub max_rss_bytes: u64,
    pub recycle_rss_bytes: u64,
}
impl Limits<'_> {
    fn check(self, rss: &RssGuard) -> io::Result<()> {
        if self.cancelled.load(Ordering::Acquire) || self.slot.is_some_and(BatchSlot::cancelled) {
            Err(ErrorKind::ConnectionAborted.into())
        } else if Instant::now() >= self.deadline {
            Err(ErrorKind::TimedOut.into())
        } else {
            rss.check()
        }
    }
}

// Always try the actual I/O first, even when cancellation is set: a complete
// buffered reply is evidence, including when it contradicts another backend.
fn ready_io<T>(
    fd: i32,
    events: i16,
    check: &impl Fn() -> io::Result<()>,
    mut op: impl FnMut() -> io::Result<T>,
) -> io::Result<T> {
    loop {
        match op() {
            Err(e) if e.kind() == ErrorKind::WouldBlock => (),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            result => return result,
        }
        check()?;
        let mut pfd = libc::pollfd {
            fd,
            events,
            revents: 0,
        };
        if unsafe { libc::poll(&mut pfd, 1, 2) } < 0 {
            let err = io::Error::last_os_error();
            if err.kind() != ErrorKind::Interrupted {
                return Err(err);
            }
        }
    }
}

fn send_frame(
    pipe: &mut ChildStdin,
    bytes: &[u8],
    check: impl Fn() -> io::Result<()>,
) -> io::Result<()> {
    for mut buf in [&(bytes.len() as u64).to_le_bytes()[..], bytes] {
        while !buf.is_empty() {
            let n = ready_io(pipe.as_raw_fd(), libc::POLLOUT, &check, || pipe.write(buf))?;
            if n == 0 {
                return Err(ErrorKind::WriteZero.into());
            }
            buf = &buf[n..];
        }
    }
    pipe.flush()
}

fn recv_frame(pipe: &mut ChildStdout, check: impl Fn() -> io::Result<()>) -> io::Result<Vec<u8>> {
    let mut read_exact = |mut buf: &mut [u8]| -> io::Result<()> {
        while !buf.is_empty() {
            let n = ready_io(pipe.as_raw_fd(), libc::POLLIN, &check, || pipe.read(buf))?;
            if n == 0 {
                return Err(ErrorKind::UnexpectedEof.into());
            }
            buf = &mut buf[n..];
        }
        Ok(())
    };
    let mut header = [0; 8];
    read_exact(&mut header)?;
    let mut bytes = vec![0; worker::frame_size(header)?];
    read_exact(&mut bytes)?;
    Ok(bytes)
}

impl IdleWorker {
    fn exchange(&mut self, bytes: &[u8], limits: Limits<'_>) -> io::Result<Vec<u8>> {
        let rss = RssGuard::new(self.child.child.id(), limits.max_rss_bytes);
        if bytes.len() <= 32 * 1024 {
            send_frame(&mut self.stdin, bytes, || limits.check(&rss))?;
            return recv_frame(&mut self.stdout, || limits.check(&rss));
        }
        // Either half can fail (or the peer can reply early). Never join a
        // writer stuck on a full pipe, nor wait for a reply after a failed write.
        let write_failed = AtomicBool::new(false);
        let read_done = AtomicBool::new(false);
        thread::scope(|s| {
            let writer = s.spawn(|| {
                let result = send_frame(&mut self.stdin, bytes, || {
                    if read_done.load(Ordering::Acquire) {
                        return Err(ErrorKind::BrokenPipe.into());
                    }
                    limits.check(&rss)
                });
                write_failed.store(result.is_err(), Ordering::Release);
                result
            });
            let reply = recv_frame(&mut self.stdout, || {
                if write_failed.load(Ordering::Acquire) {
                    return Err(ErrorKind::BrokenPipe.into());
                }
                limits.check(&rss)
            });
            read_done.store(true, Ordering::Release);
            let written = writer.join().expect("worker writer panicked");
            // Preserve a deadline/cancel/OOM from either side over its induced BrokenPipe.
            match reply {
                Err(e) if e.kind() != ErrorKind::BrokenPipe => Err(e),
                reply => written.and(reply),
            }
        })
    }
}

impl WorkerPool {
    pub(super) fn new(cap: usize) -> Self {
        Self {
            cap,
            idle: Mutex::default(),
        }
    }
    pub(super) fn run_pooled(
        &self,
        path: &Path,
        query: &Query,
        bytes: &[u8],
        limits: Limits<'_>,
        attempt: &mut Attempt,
    ) -> Result<()> {
        let backend = attempt.backend;
        let idle = {
            let mut idle = self.idle.lock().unwrap();
            let workers = idle.get_mut(&backend);
            workers.and_then(|list| {
                while let Some(mut w) = list.pop() {
                    if matches!(w.child.try_wait(), Ok(None)) {
                        return Some(w);
                    }
                }
                None
            })
        };
        let mut w = match idle {
            Some(w) => w,
            None => IdleWorker::spawn(path, backend)
                .map_err(|e| Error(format!("cannot start {}: {e}", path.display())))?,
        };
        attempt.pid = Some(w.child.child.id());
        if limits.cancelled.load(Ordering::Acquire) {
            attempt.status = Status::Cancelled;
            if matches!(w.child.try_wait(), Ok(None)) {
                let mut idle = self.idle.lock().unwrap();
                let workers = idle.entry(backend).or_default();
                if workers.len() < self.cap {
                    workers.push(w);
                }
            }
            return Ok(());
        }
        let reply = match w.exchange(bytes, limits) {
            Ok(bytes) => bytes,
            Err(e) => {
                w.child.kill()?;
                match e.kind() {
                    ErrorKind::TimedOut => attempt.status = Status::Timeout,
                    ErrorKind::ConnectionAborted => attempt.status = Status::Cancelled,
                    ErrorKind::OutOfMemory => {
                        attempt.status = Status::Unknown;
                        attempt.diagnostic = format!(
                            "{} ({} MiB)",
                            super::RSS_LIMIT_DIAGNOSTIC,
                            limits.max_rss_bytes / (1024 * 1024)
                        );
                    }
                    _ => return Err(Error(format!("worker frame I/O: {e}"))),
                }
                return Ok(());
            }
        };
        let (status, model, diagnostic, version) = worker::decode(&reply, &query.wire)?;
        let exit = w.child.try_wait()?;
        if let Some(exit) = exit
            && !exit.success()
        {
            return Err(Error(format!("worker exited with {exit}")));
        }
        attempt.status = status;
        attempt.model = model;
        attempt.diagnostic = diagnostic;
        attempt.version = version;
        if exit.is_none() {
            let bloated = limits.recycle_rss_bytes > 0
                && process_rss_bytes(w.child.child.id())
                    .is_some_and(|rss| rss > limits.recycle_rss_bytes);
            if !bloated {
                let mut idle = self.idle.lock().unwrap();
                let workers = idle.entry(backend).or_default();
                if workers.len() < self.cap {
                    workers.push(w);
                }
            }
        }
        Ok(())
    }
}
