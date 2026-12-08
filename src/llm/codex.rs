//! Local Codex proof workspace runner.
use super::{Config, Error, ErrorKind, Result};
use std::collections::BTreeMap;
use std::io::{Read, Seek, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ServiceAction {
    Continue,
    Stop,
}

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

pub(crate) fn is_cyber_flagged(logs: &Path) -> bool {
    ["agent.jsonl", "agent.stderr"].into_iter().any(|name| {
        std::fs::read_to_string(logs.join(name))
            .ok()
            .is_some_and(|text| {
                let lower = text.to_ascii_lowercase();
                lower.contains("cybersecurity risk") || lower.contains("daybreak access")
            })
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
    run_turn(
        config,
        workspace,
        prompt,
        logs,
        &mut || service().map(|()| ServiceAction::Continue),
        Turn::Ephemeral,
        &[],
    )
}

pub(crate) fn run_turn(
    config: &Config,
    workspace: &Path,
    prompt: &str,
    logs: &Path,
    service: &mut impl FnMut() -> std::result::Result<ServiceAction, String>,
    turn: Turn<'_>,
    read_roots: &[PathBuf],
) -> Result<()> {
    if prompt.len() > config.max_request_bytes {
        return Err(limit());
    }
    let mut input = tempfile::tempfile().map_err(|_| transport())?;
    input
        .write_all(prompt.as_bytes())
        .map_err(|_| transport())?;
    input.rewind().map_err(|_| transport())?;
    let filesystem = sandbox_filesystem(config, workspace, logs, read_roots)?;
    let mut command = Command::new(&config.executable);
    command
        .args([
            "exec",
            "--skip-git-repo-check",
            "--color",
            "never",
            "--json",
            "-c",
            "approval_policy=\"never\"",
            "-c",
            "default_permissions=\"vigil\"",
            "-c",
            "permissions.vigil.network.enabled=false",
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
        .arg(format!("permissions.vigil.filesystem={filesystem}"))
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
    if let Some(base_url) = &config.base_url {
        let env_key = if let Some(api_key) = &config.api_key {
            command.env("VIGIL_CODEX_API_KEY", api_key);
            "VIGIL_CODEX_API_KEY"
        } else {
            "OPENAI_API_KEY"
        };
        command
            .arg("-c")
            .arg("model_provider=\"vigil_custom\"")
            .arg("-c")
            .arg("model_providers.vigil_custom.name=\"Custom\"")
            .arg("-c")
            .arg(format!(
                "model_providers.vigil_custom.base_url={}",
                toml_string(base_url)
            ))
            .arg("-c")
            .arg(format!(
                "model_providers.vigil_custom.env_key={}",
                toml_string(env_key)
            ))
            .arg("-c")
            .arg(format!(
                "model_providers.vigil_custom.wire_api={}",
                toml_string(&config.wire_api)
            ));
    } else if let Some(api_key) = &config.api_key {
        command.env("OPENAI_API_KEY", api_key);
    }
    for entry in &config.config_overrides {
        command.arg("-c").arg(entry);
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
        if service().map_err(|e| Error::new(ErrorKind::Response, e))? == ServiceAction::Stop {
            child.stop();
            let _ = drain(&mut stdout, &mut event_log, &mut stdout_remaining);
            let _ = drain(&mut stderr, &mut diagnostic_log, &mut stderr_remaining);
            return Ok(());
        }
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

fn is_system_path(path: &Path) -> bool {
    path == Path::new("/")
        || path.starts_with("/usr")
        || path.starts_with("/lib")
        || path.starts_with("/lib64")
        || path.starts_with("/bin")
        || path.starts_with("/etc")
        || path.starts_with("/dev")
        || path.starts_with("/proc")
}

fn resolve_executable(executable: &Path) -> Option<PathBuf> {
    if executable.components().count() > 1 {
        return executable.canonicalize().ok();
    }
    let path_var = std::env::var_os("PATH")?;
    std::env::split_paths(&path_var)
        .map(|dir| dir.join(executable))
        .find(|p| {
            p.metadata()
                .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        })
        .and_then(|p| p.canonicalize().ok())
}

fn codex_install_root(executable: &Path) -> Option<PathBuf> {
    let canon = resolve_executable(executable)?;
    if is_system_path(&canon) {
        return None;
    }
    let parent = canon.parent()?;
    if parent.file_name().is_some_and(|n| n == "bin")
        && let Some(grandparent) = parent.parent()
        && !is_system_path(grandparent)
        && grandparent.file_name().is_none_or(|n| n != ".local")
        && grandparent
            .parent()
            .is_some_and(|p| p != Path::new("/home"))
    {
        return Some(grandparent.to_path_buf());
    }
    Some(parent.to_path_buf())
}

fn mapped_shared_lib_dirs() -> Vec<PathBuf> {
    let Ok(maps) = std::fs::read_to_string("/proc/self/maps") else {
        return Vec::new();
    };
    let mut dirs = Vec::new();
    for line in maps.lines() {
        let Some(path) = line.split_whitespace().nth(5) else {
            continue;
        };
        if !path.starts_with('/') {
            continue;
        }
        let path = Path::new(path);
        let is_so = path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.contains(".so"));
        if !is_so || is_system_path(path) {
            continue;
        }
        if let Ok(canon) = path.canonicalize()
            && let Some(parent) = canon.parent()
            && !is_system_path(parent)
        {
            dirs.push(parent.to_path_buf());
        }
    }
    dirs
}

fn collapse_read_paths(paths: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut unique: Vec<PathBuf> = paths
        .into_iter()
        .filter(|p| p.is_absolute() && !is_system_path(p))
        .collect();
    unique.sort();
    unique.dedup();
    let mut kept: Vec<PathBuf> = Vec::new();
    for path in unique {
        if kept
            .iter()
            .any(|ancestor| ancestor.is_dir() && path.starts_with(ancestor))
        {
            continue;
        }
        kept.push(path);
    }
    kept
}

fn toml_string(value: &str) -> String {
    let escaped = value.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{escaped}\"")
}

/// Build an allowlist-only Codex filesystem permission table (`:minimal` plus
/// workspace, case RTL roots, and checker runtime libraries — never Vigil's source tree).
fn sandbox_filesystem(
    config: &Config,
    workspace: &Path,
    logs: &Path,
    read_roots: &[PathBuf],
) -> Result<String> {
    let mut raw_reads = Vec::new();
    if let Some(root) = codex_install_root(&config.executable) {
        raw_reads.push(root);
    }
    raw_reads.extend(mapped_shared_lib_dirs());
    for root in read_roots {
        raw_reads.push(root.canonicalize().unwrap_or_else(|_| root.clone()));
    }
    let write_root = workspace
        .canonicalize()
        .unwrap_or_else(|_| workspace.to_path_buf());
    let mut entries: BTreeMap<String, &'static str> = BTreeMap::new();
    entries.insert(":minimal".into(), "read");
    let logs = logs.canonicalize().map_err(|_| transport())?;
    for path in collapse_read_paths(raw_reads) {
        if logs.starts_with(&path) {
            return Err(Error::new(
                ErrorKind::Configuration,
                format!(
                    "agent logs overlap read root {}; place the run directory outside RTL and tool directories",
                    path.display()
                ),
            ));
        }
        entries.insert(path.to_string_lossy().into_owned(), "read");
    }
    entries.insert(write_root.to_string_lossy().into_owned(), "write");
    let body: Vec<String> = entries
        .into_iter()
        .map(|(k, v)| format!("{}={}", toml_string(&k), toml_string(v)))
        .collect();
    Ok(format!("{{{}}}", body.join(",")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sandbox_filesystem_allows_workspace_and_blocks_vigil_source_tree() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("run");
        let ws = root.join("proof");
        std::fs::create_dir_all(&ws).unwrap();
        let exe = std::env::current_exe().unwrap();
        let config = Config::default();
        assert!(sandbox_filesystem(&config, &ws, &root, std::slice::from_ref(&root)).is_err());
        let fs = sandbox_filesystem(&config, &ws, &root, std::slice::from_ref(&exe)).unwrap();
        assert!(fs.contains("\":minimal\"=\"read\""), "{fs}");
        assert!(
            fs.contains(&format!(
                "{}=\"write\"",
                toml_string(&ws.canonicalize().unwrap().to_string_lossy())
            )),
            "{fs}"
        );
        assert!(
            fs.contains(&format!(
                "{}=\"read\"",
                toml_string(&exe.canonicalize().unwrap().to_string_lossy())
            )),
            "{fs}"
        );
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
            .canonicalize()
            .unwrap();
        for forbidden in [
            manifest.clone(),
            manifest.join("src"),
            manifest.join("docs"),
            manifest.join("cpp"),
            manifest.join("tests"),
        ] {
            let quoted = toml_string(&forbidden.to_string_lossy());
            assert!(
                !fs.contains(&format!("{quoted}=\"read\""))
                    && !fs.contains(&format!("{quoted}=\"write\"")),
                "sandbox unexpectedly exposed {}: {fs}",
                forbidden.display()
            );
        }
    }
}
