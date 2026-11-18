//! Local Codex proof workspace; the final chat message is never a certificate.
use super::{Config, Error, ErrorKind, Result};
use std::io::{Read, Seek, Write};
use std::os::fd::AsRawFd;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Clone, Copy)]
pub enum Turn<'a> {
    Ephemeral,
    Start,
    Resume(&'a str),
}

pub(crate) fn thread_id(log: &Path) -> Option<String> {
    std::fs::read_to_string(log).ok()?.lines().find_map(|line| {
        let event: serde_json::Value = serde_json::from_str(line).ok()?;
        let id = event["thread_id"].as_str()?;
        (event["type"] == "thread.started" && valid_id(id)).then(|| id.to_owned())
    })
}

fn valid_id(id: &str) -> bool {
    id.len() == 36
        && id.bytes().enumerate().all(|(i, c)| {
            if matches!(i, 8 | 13 | 18 | 23) {
                c == b'-'
            } else {
                c.is_ascii_hexdigit()
            }
        })
}

pub fn run(
    config: &Config,
    workspace: &Path,
    prompt: &str,
    logs: &Path,
    service: &mut impl FnMut() -> std::result::Result<(), String>,
) -> Result<()> {
    run_turn(config, workspace, prompt, logs, service, Turn::Ephemeral)
}

pub(crate) fn run_turn(
    config: &Config,
    workspace: &Path,
    prompt: &str,
    logs: &Path,
    service: &mut impl FnMut() -> std::result::Result<(), String>,
    turn: Turn<'_>,
) -> Result<()> {
    if prompt.len() > config.max_request_bytes {
        return Err(limit());
    }
    let mut input = tempfile::tempfile().map_err(|_| transport())?;
    input
        .write_all(prompt.as_bytes())
        .map_err(|_| transport())?;
    input.rewind().map_err(|_| transport())?;
    let mut command = Command::new(&config.executable);
    command
        .args([
            "exec",
            "--skip-git-repo-check",
            "--sandbox",
            "workspace-write",
            "--color",
            "never",
            "--json",
            "-c",
            "approval_policy=\"never\"",
            "-c",
            "sandbox_workspace_write.writable_roots=[]",
            "-c",
            "sandbox_workspace_write.exclude_slash_tmp=true",
            "-c",
            "sandbox_workspace_write.exclude_tmpdir_env_var=true",
            "--disable",
            "plugins",
            "--disable",
            "remote_plugin",
            "--disable",
            "plugin_hooks",
            "--disable",
            "skill_mcp_dependency_install",
            "--disable",
            "goals",
        ])
        .arg("-c")
        .arg(format!("model_reasoning_effort=\"{}\"", config.effort))
        .current_dir(workspace)
        .stdin(input)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    if let Some(model) = &config.model {
        command.arg("--model").arg(model);
    }
    if let Some(profile) = &config.profile {
        command.arg("--profile").arg(profile);
    }
    match turn {
        Turn::Ephemeral => {
            command.arg("--ephemeral");
        }
        Turn::Start => (),
        Turn::Resume(id) if valid_id(id) => {
            command.args(["resume", id]);
        }
        Turn::Resume(_) => {
            return Err(Error::new(
                ErrorKind::Configuration,
                "invalid resume thread ID",
            ));
        }
    }
    command.arg("-");
    let mut child = RunningChild(Some(command.spawn().map_err(|error| {
        Error::new(
            ErrorKind::Transport,
            format!("cannot start Codex CLI: {error}; check VIGIL_CODEX_BIN or PATH"),
        )
    })?));
    let process = child.0.as_mut().unwrap();
    let mut stdout = process.stdout.take().unwrap();
    let mut stderr = process.stderr.take().unwrap();
    nonblocking(&stdout)?;
    nonblocking(&stderr)?;
    let started = Instant::now();
    let mut stdout_remaining = config.max_response_bytes;
    let mut stderr_remaining = config.max_response_bytes;
    let mut event_log = std::fs::File::create(logs.join("agent.jsonl")).map_err(|_| transport())?;
    let mut diagnostic_log =
        std::fs::File::create(logs.join("agent.stderr")).map_err(|_| transport())?;
    loop {
        drain(&mut stdout, &mut event_log, &mut stdout_remaining)?;
        drain(&mut stderr, &mut diagnostic_log, &mut stderr_remaining)?;
        service().map_err(|e| Error::new(ErrorKind::Response, e))?;
        if let Some(status) = child
            .0
            .as_mut()
            .unwrap()
            .try_wait()
            .map_err(|_| transport())?
        {
            child.stop();
            drain(&mut stdout, &mut event_log, &mut stdout_remaining)?;
            drain(&mut stderr, &mut diagnostic_log, &mut stderr_remaining)?;
            return if status.success() {
                Ok(())
            } else {
                Err(Error::new(
                    ErrorKind::Process,
                    format!("Codex CLI failed ({status})"),
                ))
            };
        }
        if started.elapsed() >= config.timeout {
            return Err(Error::new(ErrorKind::Timeout, "Codex CLI timed out"));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

fn nonblocking(pipe: &impl AsRawFd) -> Result<()> {
    // SAFETY: the pipe owns this live descriptor; fcntl does not retain it.
    let flags = unsafe { libc::fcntl(pipe.as_raw_fd(), libc::F_GETFL) };
    if flags < 0
        || unsafe { libc::fcntl(pipe.as_raw_fd(), libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0
    {
        return Err(transport());
    }
    Ok(())
}

fn drain(pipe: &mut impl Read, log: &mut impl Write, remaining: &mut usize) -> Result<()> {
    let mut buffer = [0; 8192];
    // Every read consumes budget, so even a continuously writing child cannot
    // keep this loop running indefinitely or exhaust unbounded memory.
    loop {
        match pipe.read(&mut buffer) {
            Ok(0) => return Ok(()),
            Ok(n) => {
                if n > *remaining {
                    return Err(limit());
                }
                log.write_all(&buffer[..n]).map_err(|_| transport())?;
                *remaining -= n;
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => return Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return Err(transport()),
        }
    }
}

struct RunningChild(Option<Child>);

impl RunningChild {
    fn stop(&mut self) {
        if let Some(mut child) = self.0.take() {
            // SAFETY: only the new subprocess's dedicated process group is targeted.
            unsafe {
                libc::kill(-(child.id() as libc::pid_t), libc::SIGKILL);
            }
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

impl Drop for RunningChild {
    fn drop(&mut self) {
        self.stop();
    }
}

fn transport() -> Error {
    Error::new(ErrorKind::Transport, "Codex CLI transport failed")
}

fn limit() -> Error {
    Error::new(ErrorKind::Limit, "LLM byte limit exceeded")
}
