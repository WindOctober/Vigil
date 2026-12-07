//! Host-owned checking with atomic file IPC confined to the proof workspace.
//! Workspace feedback is advisory; only a fresh host final check accepts a candidate.
use super::{
    Config,
    codex::{ServiceAction, Turn},
};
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

struct CheckBudget {
    max_checks: usize,
    max_frontend_retries: usize,
    check_count: usize,
    frontend_count: usize,
    total_requests: usize,
}

impl CheckBudget {
    /// Return whether this result charges the formal budget.
    fn charge(&mut self, result: &CheckResult) -> bool {
        if !result.accepted
            && (result.feedback["frontend_error"] == true
                || result.feedback["describe_only"] == true)
            && self.frontend_count < self.max_frontend_retries
        {
            self.frontend_count += 1;
            false
        } else {
            self.check_count = self.check_count.saturating_add(1).min(self.max_checks);
            true
        }
    }

    fn remaining_checks(&self) -> usize {
        self.max_checks - self.check_count
    }

    fn remaining_frontend_retries(&self) -> usize {
        self.max_frontend_retries - self.frontend_count
    }
}

#[derive(serde::Serialize)]
pub struct RunReport {
    pub accepted: bool,
    pub thread_id: Option<String>,
    pub certificate: Option<PathBuf>,
    pub final_check: CheckResult,
    pub agent_error: Option<String>,
    pub checks_path: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallback_from: Option<String>,
    pub elapsed_ms: u64,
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
    run_turn_checked(
        instructions,
        config,
        &mut |source, _| check(source),
        executable,
        directory,
        max_checks,
        turn,
        &[],
    )
}

struct WorkspaceMailbox {
    workspace: PathBuf,
    dir: PathBuf,
    _handle: std::fs::File,
    host_path: PathBuf,
    check_command: String,
    seen: HashSet<String>,
}

impl WorkspaceMailbox {
    fn create(workspace: PathBuf, executable: &Path) -> Result<Self, String> {
        std::fs::create_dir(&workspace).map_err(|e| e.to_string())?;
        let dir = workspace.join(".checks");
        std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
        // Anchor host I/O to the original directory inode. An agent can rename or
        // replace workspace entries; it must not redirect host writes through a
        // symlink between a pathname check and an atomic response publication.
        let handle = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(&dir)
            .map_err(|e| e.to_string())?;
        let host_path = PathBuf::from(format!("/proc/self/fd/{}", handle.as_raw_fd()));
        let check_command = format!(
            "{} --check-candidate {} candidate.txt",
            shell_quote(executable),
            shell_quote(&dir)
        );
        Ok(Self {
            workspace,
            dir,
            _handle: handle,
            host_path,
            check_command,
            seen: HashSet::new(),
        })
    }
}

fn format_initial_prompt(
    instructions: &str,
    check_command: &str,
    max_checks: usize,
    max_frontend_retries: usize,
) -> String {
    format!(
        "{instructions}\n\nChecker command:\n{check_command}\nBudgets: {max_checks} formal checks; {max_frontend_retries} separate frontend-error retries.\nKeep scratch files local; stop on acceptance.\n"
    )
}

/// A checker may cache searches, but must return `accepted` only after a fresh
/// host check of the supplied bytes, including for mailbox submissions.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_turn_checked(
    instructions: &str,
    config: &Config,
    check: &mut dyn FnMut(&str, bool) -> CheckResult,
    executable: &Path,
    directory: &Path,
    max_checks: usize,
    turn: super::codex::Turn<'_>,
    extra_read_roots: &[PathBuf],
) -> Result<RunReport, String> {
    if max_checks == 0 {
        return Err("check budget must be positive".into());
    }
    let max_frontend_retries = max_checks.min(8);
    let max_attempts = max_checks.saturating_add(max_frontend_retries);
    let mut budget = CheckBudget {
        max_checks,
        max_frontend_retries,
        check_count: 0,
        frontend_count: 0,
        total_requests: 0,
    };
    std::fs::create_dir(directory).map_err(|e| e.to_string())?;
    let directory = directory.canonicalize().map_err(|e| e.to_string())?;
    let mut mb = WorkspaceMailbox::create(directory.join("proof"), executable)?;
    let prompt = format_initial_prompt(
        instructions,
        &mb.check_command,
        max_checks,
        max_frontend_retries,
    );
    std::fs::write(directory.join("prompt.md"), &prompt).map_err(|e| e.to_string())?;
    let checks_path = directory.join("checks.jsonl");
    let mut check_log = std::fs::File::create(&checks_path).map_err(|e| e.to_string())?;
    let mut service = |mb: &mut WorkspaceMailbox,
                       check: &mut dyn FnMut(&str, bool) -> CheckResult,
                       budget: &mut CheckBudget|
     -> Result<Option<(String, CheckResult)>, String> {
        let metadata = mb.dir.symlink_metadata().map_err(|e| e.to_string())?;
        if !metadata.is_dir() {
            return Err("checker mailbox was replaced".into());
        }
        let entries = std::fs::read_dir(&mb.host_path).map_err(|e| e.to_string())?;
        for (index, entry) in entries.enumerate() {
            // Allow request/response pairs and pending files within the configured budget.
            if index >= max_attempts.saturating_mul(4) {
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
            if !mb.seen.insert(id.to_owned()) {
                continue;
            }
            let request = budget.total_requests;
            budget.total_requests += 1;
            let mut verified = None;
            let response = if budget.remaining_checks() == 0 {
                json!({"request_id":id, "accepted":false, "feedback":{"error":"check budget exhausted"}})
            } else {
                let source = read_candidate(&entry.path());
                let result = match &source {
                    Ok(source) => {
                        std::fs::write(directory.join(format!("check-{request:03}.txt")), source)
                            .map_err(|e| e.to_string())?;
                        check(source, false)
                    }
                    Err(error) => CheckResult {
                        accepted: false,
                        feedback: json!({"error":error}),
                    },
                };
                let charged = budget.charge(&result);
                let mut response = serde_json::to_value(&result).map_err(|e| e.to_string())?;
                if result.accepted {
                    verified = Some((source?, result));
                }
                response["request_id"] = json!(id);
                response["budget_charged"] = json!(charged);
                response["remaining_checks"] = json!(budget.remaining_checks());
                response["remaining_frontend_retries"] = json!(budget.remaining_frontend_retries());
                serde_json::to_writer(&mut check_log, &response).map_err(|e| e.to_string())?;
                check_log.write_all(b"\n").map_err(|e| e.to_string())?;
                response
            };
            let bytes = serde_json::to_vec_pretty(&response).unwrap();
            atomic_write(&mb.host_path.join(format!("response-{id}.json")), &bytes)?;
            if verified.is_some() {
                return Ok(verified);
            }
        }
        Ok(None)
    };
    let mut attempt_root = directory.clone();
    let mut logs = attempt_root.clone();
    let mut message = prompt;
    let mut expected = match turn {
        Turn::Resume(id) => Some(id.to_owned()),
        _ => None,
    };
    let mut active_config = config.clone();
    let mut effective_turn = turn;
    let mut fallback_from: Option<String> = None;
    let mut read_roots = Vec::with_capacity(extra_read_roots.len() + 2);
    read_roots.push(
        executable
            .canonicalize()
            .unwrap_or_else(|_| executable.to_path_buf()),
    );
    read_roots.extend_from_slice(extra_read_roots);
    let base_roots = read_roots.len();
    let mut started = Instant::now();
    let mut attempts = 0;
    let (agent, thread_id, final_source, final_check, accepted) = loop {
        attempts += 1;
        let mut limits = active_config.clone();
        limits.timeout = active_config.timeout.saturating_sub(started.elapsed());
        let mut accepted_in_turn = None;
        let workspace_path = mb.workspace.clone();
        let agent = super::codex::run_turn(
            &limits,
            &workspace_path,
            &message,
            &logs,
            &mut || {
                accepted_in_turn = service(&mut mb, check, &mut budget)?;
                Ok(if accepted_in_turn.is_some() {
                    ServiceAction::Stop
                } else {
                    ServiceAction::Continue
                })
            },
            expected.as_deref().map_or(effective_turn, Turn::Resume),
            &read_roots,
        );
        let id = super::codex::thread_id(&logs.join("agent.jsonl"));
        let id_matches = expected.as_ref().is_none_or(|e| Some(e) == id.as_ref());
        let published_id = id_matches.then(|| id.clone()).flatten();
        if let Some((source, result)) = accepted_in_turn {
            break (agent, published_id, Ok(source), result, true);
        }
        let session_ok = match effective_turn {
            Turn::Ephemeral => true,
            _ => agent.is_ok() && id.is_some() && id_matches,
        };
        let source = read_candidate(&mb.workspace.join("candidate.txt"));
        let result = match &source {
            Ok(source) => check(source, true),
            Err(error) => CheckResult {
                accepted: false,
                feedback: json!({"error":error}),
            },
        };
        let accepted = result.accepted;
        // Without a host stop, verify final workspace bytes afresh. A valid host-checked
        // certificate stays accepted even if the agent exits non-zero afterward;
        // session_ok still gates whether a rejected turn may be resumed.
        budget.charge(&result);
        if !accepted
            && agent.is_err()
            && fallback_from.is_none()
            && let Some(fallback) = active_config.fallback_model.clone()
            && active_config.model.as_deref() != Some(fallback.as_str())
            && super::codex::is_cyber_flagged(&logs)
        {
            fallback_from = active_config.model.take();
            active_config.model = Some(fallback);
            active_config.fallback_model = None;
            // Fresh timeout, fresh check budget, fresh workspace/mailbox, and fresh thread.
            started = Instant::now();
            attempts = 0;
            budget.check_count = 0;
            budget.frontend_count = 0;
            expected = None;
            effective_turn = if matches!(turn, Turn::Ephemeral) {
                Turn::Ephemeral
            } else {
                Turn::Start
            };
            read_roots.truncate(base_roots);
            // Keep the same directory depth as `directory/proof` so relative paths (`../../rtl`) match.
            mb = WorkspaceMailbox::create(directory.join("proof-fallback"), executable)?;
            message = format_initial_prompt(
                instructions,
                &mb.check_command,
                max_checks,
                max_frontend_retries,
            );
            attempt_root = directory.join("fallback");
            logs = attempt_root.clone();
            std::fs::create_dir(&logs).map_err(|e| e.to_string())?;
            std::fs::write(logs.join("prompt.md"), &message).map_err(|e| e.to_string())?;
            continue;
        }
        if accepted
            || !session_ok
            || matches!(effective_turn, Turn::Ephemeral)
            || budget.remaining_checks() == 0
            || attempts >= max_attempts
            || started.elapsed() >= active_config.timeout
        {
            break (agent, published_id, source, result, accepted);
        }
        expected = id;
        logs = attempt_root.join(format!("retry-{attempts:02}"));
        std::fs::create_dir(&logs).map_err(|e| e.to_string())?;
        let evidence = logs.join("feedback.json");
        std::fs::write(
            &evidence,
            serde_json::to_vec_pretty(&result.feedback).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let relative = evidence.strip_prefix(&directory).unwrap().display();
        let mut feedback = result
            .feedback
            .get("next_check")
            .unwrap_or(&result.feedback)
            .to_string();
        if let Some((end, _)) = feedback.char_indices().nth(1500) {
            feedback.truncate(end);
            feedback.push_str("\n... (truncated)");
        }
        message = format!(
            "Candidate not accepted. Remaining checks: {}. Remaining frontend retries: {}.\nHost feedback:\n{feedback}\nFull evidence: ../{relative}",
            budget.remaining_checks(),
            budget.remaining_frontend_retries(),
        );
        read_roots.truncate(base_roots);
        read_roots.push(evidence);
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
        model: active_config.model,
        fallback_from,
        elapsed_ms: started.elapsed().as_millis() as u64,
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
