//! Host-owned checking with atomic file IPC confined to the proof workspace.
//! Workspace feedback is advisory; only a fresh host final check accepts a candidate.
use super::Config;
use crate::workspace::read_candidate;
use serde_json::{Value, json};
use std::collections::HashSet;
use std::io::Write;
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

fn atomic_write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let mut file = tempfile::NamedTempFile::new_in(path.parent().ok_or("missing output parent")?)
        .map_err(|e| e.to_string())?;
    file.write_all(bytes).map_err(|e| e.to_string())?;
    file.persist(path).map_err(|e| e.to_string())?;
    Ok(())
}

/// Submit only candidate bytes, never a client-supplied goal or compilation options.
pub fn check_workspace(mailbox: &Path, candidate: &Path) -> Result<Value, String> {
    let source = read_candidate(candidate)?;
    let mut file = tempfile::Builder::new()
        .prefix(".pending-")
        .tempfile_in(mailbox)
        .map_err(|e| e.to_string())?;
    file.write_all(source.as_bytes())
        .map_err(|e| e.to_string())?;
    let id = file
        .path()
        .file_name()
        .unwrap()
        .to_string_lossy()
        .trim_start_matches(".pending-")
        .to_owned();
    let request = mailbox.join(format!("request-{id}.txt"));
    file.persist_noclobber(&request)
        .map_err(|e| e.to_string())?;
    let response = mailbox.join(format!("response-{id}.json"));
    let deadline = Instant::now() + Duration::from_secs(3600);
    loop {
        // Host diagnostics can exceed the SVA certificate size limit.
        match std::fs::read_to_string(&response) {
            Ok(text) => {
                let value: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
                if value["request_id"] != id {
                    return Err("checker reply has a different request identity".into());
                }
                return Ok(value);
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.to_string()),
        }
        if Instant::now() >= deadline {
            return Err("host checker response timed out".into());
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Result of a host-selected component check, not an intrinsic property verdict.
#[derive(serde::Serialize)]
pub struct CheckResult {
    pub accepted: bool,
    pub feedback: Value,
}

#[derive(serde::Serialize)]
pub struct RunReport {
    pub accepted: bool,
    pub thread_id: Option<String>,
    pub certificate: Option<PathBuf>,
    pub final_check: CheckResult,
    pub agent_error: Option<String>,
    pub checks_path: PathBuf,
}

pub fn run(
    instructions: &str,
    config: &Config,
    check: &mut dyn FnMut(&str) -> CheckResult,
    executable: &Path,
    directory: &Path,
    max_checks: usize,
) -> Result<RunReport, String> {
    run_turn(
        instructions,
        config,
        check,
        executable,
        directory,
        max_checks,
        super::codex::Turn::Ephemeral,
    )
}

pub fn run_turn(
    instructions: &str,
    config: &Config,
    check: &mut dyn FnMut(&str) -> CheckResult,
    executable: &Path,
    directory: &Path,
    max_checks: usize,
    turn: super::codex::Turn<'_>,
) -> Result<RunReport, String> {
    if max_checks == 0 {
        return Err("check budget must be positive".into());
    }
    std::fs::create_dir(directory).map_err(|e| e.to_string())?;
    let directory = directory.canonicalize().map_err(|e| e.to_string())?;
    let workspace = directory.join("proof");
    std::fs::create_dir(&workspace).map_err(|e| e.to_string())?;
    let mailbox = workspace.join(".checks");
    std::fs::create_dir(&mailbox).map_err(|e| e.to_string())?;
    // Anchor host I/O to the original directory inode. An agent can rename or
    // replace workspace entries; it must not redirect host writes through a
    // symlink between a pathname check and an atomic response publication.
    let mailbox_handle = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(&mailbox)
        .map_err(|e| e.to_string())?;
    let host_mailbox = PathBuf::from(format!("/proc/self/fd/{}", mailbox_handle.as_raw_fd()));
    let check_command = format!(
        "{} --check-candidate {} candidate.txt",
        shell_quote(executable),
        shell_quote(&mailbox)
    );
    let prompt = format!(
        "{instructions}\n\nEdit candidate.txt only. Host feedback cannot be replaced by an agent-authored verdict.\nChecker command:\n{check_command}\nMaximum checks: {max_checks}.\n"
    );
    std::fs::write(directory.join("prompt.md"), &prompt).map_err(|e| e.to_string())?;
    let checks_path = directory.join("checks.jsonl");
    let mut check_log = std::fs::File::create(&checks_path).map_err(|e| e.to_string())?;
    let mut check_count = 0;
    let mut seen = HashSet::new();
    let mut service = |check: &mut dyn FnMut(&str) -> CheckResult,
                       used: &mut usize|
     -> Result<(), String> {
        let metadata = mailbox.symlink_metadata().map_err(|e| e.to_string())?;
        if !metadata.is_dir() {
            return Err("checker mailbox was replaced".into());
        }
        let entries = std::fs::read_dir(&host_mailbox).map_err(|e| e.to_string())?;
        for (index, entry) in entries.enumerate() {
            // Allow request/response pairs and pending files within the configured budget.
            if index >= max_checks.saturating_mul(4) {
                return Err("checker mailbox entry limit exceeded".into());
            }
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry.file_name();
            let name = name.to_str().ok_or("invalid checker request name")?;
            let Some(id) = name
                .strip_prefix("request-")
                .and_then(|s| s.strip_suffix(".txt"))
            else {
                continue;
            };
            if id.is_empty() || id.len() > 64 || !id.bytes().all(|c| c.is_ascii_alphanumeric()) {
                return Err("invalid checker request identity".into());
            }
            if !seen.insert(id.to_owned()) {
                continue;
            }
            let check_count = *used;
            let mut response = if check_count >= max_checks {
                json!({"accepted":false, "feedback":{"error":"check budget exhausted"}})
            } else {
                match read_candidate(&entry.path()) {
                    Ok(source) => {
                        std::fs::write(
                            directory.join(format!("check-{check_count:03}.txt")),
                            &source,
                        )
                        .map_err(|e| e.to_string())?;
                        serde_json::to_value(check(&source)).map_err(|e| e.to_string())?
                    }
                    Err(error) => json!({"accepted":false, "feedback":{"error":error}}),
                }
            };
            response["request_id"] = json!(id);
            if check_count < max_checks {
                serde_json::to_writer(&mut check_log, &response).map_err(|e| e.to_string())?;
                check_log.write_all(b"\n").map_err(|e| e.to_string())?;
                *used += 1;
            }
            let bytes = serde_json::to_vec_pretty(&response).unwrap();
            atomic_write(&host_mailbox.join(format!("response-{id}.json")), &bytes)?;
        }
        Ok(())
    };
    use super::codex::Turn;
    let mut logs = directory.clone();
    let mut message = prompt;
    let mut expected = match turn {
        Turn::Resume(id) => Some(id.to_owned()),
        _ => None,
    };
    let started = Instant::now();
    let mut attempts = 0;
    let (agent, thread_id, final_source, final_check, accepted) = loop {
        attempts += 1;
        let mut limits = config.clone();
        limits.timeout = config.timeout.saturating_sub(started.elapsed());
        let agent = super::codex::run_turn(
            &limits,
            &workspace,
            &message,
            &logs,
            &mut || service(check, &mut check_count),
            expected.as_deref().map_or(turn, Turn::Resume),
        );
        let id = super::codex::thread_id(&logs.join("agent.jsonl"));
        let session_ok = match turn {
            Turn::Ephemeral => true,
            _ => {
                agent.is_ok()
                    && id.is_some()
                    && expected.as_ref().is_none_or(|e| Some(e) == id.as_ref())
            }
        };
        let source = read_candidate(&workspace.join("candidate.txt"));
        let result = match &source {
            Ok(source) => check(source),
            Err(error) => CheckResult {
                accepted: false,
                feedback: json!({"error":error}),
            },
        };
        let accepted = result.accepted && session_ok;
        // A final rejection also spends budget if the agent never used its mailbox.
        check_count = check_count.saturating_add(1);
        if accepted
            || !session_ok
            || matches!(turn, Turn::Ephemeral)
            || check_count >= max_checks
            || started.elapsed() >= config.timeout
        {
            break (agent, id, source, result, accepted);
        }
        expected = id;
        logs = directory.join(format!("retry-{attempts:02}"));
        std::fs::create_dir(&logs).map_err(|e| e.to_string())?;
        message = format!(
            "The host rejected the final candidate. Continue this same stage and edit candidate.txt in the current workspace. Do not change the goal, premises or RTL. Use the checker before finishing. Remaining check budget: {}.\nChecker command: {check_command}\nHost feedback:\n{}",
            max_checks - check_count,
            result.feedback
        );
        std::fs::write(logs.join("prompt.md"), &message).map_err(|e| e.to_string())?;
    };
    let certificate: Option<PathBuf> = if accepted {
        let path = directory.join("accepted.txt");
        atomic_write(&path, final_source.as_ref().unwrap().as_bytes())?;
        Some(path)
    } else {
        None
    };
    let report = RunReport {
        accepted,
        thread_id,
        certificate,
        final_check,
        agent_error: agent.err().map(|e| e.to_string()),
        checks_path,
    };
    atomic_write(
        &directory.join("report.json"),
        &serde_json::to_vec_pretty(&report).unwrap(),
    )?;
    Ok(report)
}

fn shell_quote(path: &Path) -> String {
    format!("'{}'", path.to_string_lossy().replace('\'', "'\"'\"'"))
}
