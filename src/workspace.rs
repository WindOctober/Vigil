//! Filesystem presentation and certificate input shared by clients.
use crate::verification::task::{MAX_CERTIFICATE_BYTES, Task};
use std::path::Path;
pub fn write_context(task: &Task, directory: &Path) -> Result<(), String> {
    let description = task.describe();
    std::fs::create_dir(directory).map_err(|e| e.to_string())?;
    if let Some(startup) = description.startup {
        let json = serde_json::to_vec_pretty(startup).map_err(|e| e.to_string())?;
        std::fs::write(directory.join("startup.json"), json).map_err(|e| e.to_string())?;
    }
    let system = description.transitions?;
    let target = description
        .baseline
        .design
        .design
        .property(description.baseline.graph.contract().target.unwrap());
    let temporal: Vec<_> = description
        .baseline
        .graph
        .contract()
        .temporal
        .iter()
        .map(|id| description.baseline.design.design.property(*id))
        .collect();
    let text = format!(
        "Fixed target: {}\nFixed proof scope (vig_scope): {}\nInitial policy: {:?}\nParameters: {:?}\nDefines: {:?}\nClock schedule: {:?}\nTarget VIR: {target:#?}\nDeferred temporal premises: {temporal:#?}\n\n{}",
        description.target,
        description.scope,
        description.initial,
        description.request.parameters,
        description.request.defines,
        system.clocking_info(&description.baseline.design.design),
        system.describe_transitions(&description.baseline.design.design)
    );
    std::fs::write(directory.join("obligation.txt"), text).map_err(|e| e.to_string())?;
    for (index, source) in description.request.source_files.iter().enumerate() {
        let bytes = std::fs::read(source).map_err(|e| e.to_string())?;
        std::fs::write(directory.join(format!("source-{index}.sv")), bytes)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub fn read_candidate(path: &Path) -> Result<String, String> {
    use std::io::Read;
    use std::os::unix::fs::OpenOptionsExt;
    let file = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| format!("cannot read candidate: {e}"))?;
    let metadata = file.metadata().map_err(|e| e.to_string())?;
    if !metadata.is_file() || metadata.len() > MAX_CERTIFICATE_BYTES as u64 {
        return Err("candidate must be a regular file of at most one MiB".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_CERTIFICATE_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > MAX_CERTIFICATE_BYTES {
        return Err("candidate exceeds one MiB".into());
    }
    String::from_utf8(bytes).map_err(|_| "candidate is not UTF-8".into())
}
