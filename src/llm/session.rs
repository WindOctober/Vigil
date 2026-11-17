//! Host-owned checking with atomic file IPC confined to the proof workspace.
//! Workspace feedback is advisory; only a fresh host final check accepts a proof.
use super::Config;
use crate::solver::Portfolio;
use crate::verification::outcome::{CheckResult, TaskResult, Verdict};
use crate::verification::task::Task;
use crate::workspace::{self, read_candidate};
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
    let request = mailbox.join(format!("request-{id}.sva"));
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

#[derive(serde::Serialize)]
pub struct RunReport {
    pub verdict: Verdict,
    pub certificate: Option<PathBuf>,
    pub final_check: TaskResult,
    pub agent_error: Option<String>,
    pub checks_path: PathBuf,
}

pub fn run(
    task: &Task,
    config: &Config,
    solver: &Portfolio,
    executable: &Path,
    directory: &Path,
    max_checks: usize,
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
    workspace::write_context(task, &directory.join("context"))?;
    task.ensure_supported()?;
    let check_command = format!(
        "{} --check-candidate {} candidate.sva",
        shell_quote(executable),
        shell_quote(&mailbox)
    );
    let prompt = format!(
        "{}\n\nFixed target: {}\nChecker command:\n{}\n\nContext: ../context/obligation.txt and ../context/source-*.sv\nMaximum checks: {max_checks}.\n",
        include_str!("prompt.md"),
        task.target(),
        check_command
    );
    std::fs::write(directory.join("prompt.md"), &prompt).map_err(|e| e.to_string())?;
    let checks_path = directory.join("checks.jsonl");
    let mut check_log = std::fs::File::create(&checks_path).map_err(|e| e.to_string())?;
    let mut check_count = 0;
    let mut seen = HashSet::new();
    let mut service = || -> Result<(), String> {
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
                .and_then(|s| s.strip_suffix(".sva"))
            else {
                continue;
            };
            if id.is_empty() || id.len() > 64 || !id.bytes().all(|c| c.is_ascii_alphanumeric()) {
                return Err("invalid checker request identity".into());
            }
            if !seen.insert(id.to_owned()) {
                continue;
            }
            let mut response = if check_count >= max_checks {
                json!({"verdict":"BudgetExhausted"})
            } else {
                match read_candidate(&entry.path()) {
                    Ok(source) => {
                        std::fs::write(
                            directory.join(format!("check-{check_count:03}.sva")),
                            &source,
                        )
                        .map_err(|e| e.to_string())?;
                        serde_json::to_value(task.check(&source, solver))
                            .map_err(|e| e.to_string())?
                    }
                    Err(error) => json!({"verdict":"RejectedInput", "detail":error}),
                }
            };
            response["request_id"] = json!(id);
            if check_count < max_checks {
                serde_json::to_writer(&mut check_log, &response).map_err(|e| e.to_string())?;
                check_log.write_all(b"\n").map_err(|e| e.to_string())?;
                check_count += 1;
            }
            let bytes = serde_json::to_vec_pretty(&response).unwrap();
            atomic_write(&host_mailbox.join(format!("response-{id}.json")), &bytes)?;
        }
        Ok(())
    };
    let agent = super::codex::run(config, &workspace, &prompt, &directory, &mut service);
    // Diagnostic messages (even forged ones) never authorize final bytes.
    let final_source = read_candidate(&workspace.join("candidate.sva"));
    let final_check = match &final_source {
        Ok(source) => TaskResult::Single(task.check(source, solver)),
        Err(error) => TaskResult::Single(CheckResult::Rejected(error.clone())),
    };
    let proven = final_check.verdict() == Verdict::Proven;
    let certificate: Option<PathBuf> = if proven {
        let path = directory.join("accepted.sva");
        atomic_write(&path, final_source.as_ref().unwrap().as_bytes())?;
        Some(path)
    } else {
        None
    };
    let report = RunReport {
        verdict: if proven {
            Verdict::Proven
        } else {
            Verdict::NotProven
        },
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
