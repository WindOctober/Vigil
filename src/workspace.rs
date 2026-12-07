//! Filesystem presentation and certificate input shared by clients.
use crate::initialization::InitialState;
use crate::{
    symbolic::{qualified_name, transition::TransitionSystem},
    verification::task::{MAX_CERTIFICATE_BYTES, Task},
    vir::{Design, ScopeKind, SignalStorage, VirType},
};
use std::collections::HashSet;
use std::fmt::Write as _;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

fn is_executable(path: &Path) -> bool {
    path.metadata()
        .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

pub(crate) fn find_verilator() -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("VIGIL_VERILATOR_BIN") {
        let path = PathBuf::from(path);
        if is_executable(&path) {
            return Some(path);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        for ancestor in exe.ancestors().skip(1).take(5) {
            let candidate = ancestor.join(".envs/verilator/bin/verilator");
            if is_executable(&candidate) {
                return Some(candidate);
            }
        }
    }
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|dir| dir.join("verilator"))
        .find(|path| is_executable(path))
}

/// Minimal read-only filesystem roots required to read or simulate this case's
/// RTL without exposing Vigil's own source tree or sibling benchmark cases.
pub(crate) fn simulation_read_roots(task: &Task) -> Vec<PathBuf> {
    let request = task.compile_request();
    let mut roots = Vec::new();
    for dir in &request.include_dirs {
        if let Ok(path) = Path::new(dir).canonicalize() {
            roots.push(path);
        }
    }
    for source in &request.source_files {
        if let Ok(path) = Path::new(source).canonicalize()
            && let Some(parent) = path.parent()
        {
            roots.push(parent.to_path_buf());
        }
    }
    if let Some(verilator) = find_verilator()
        && let Ok(canon) = verilator.canonicalize()
        && let Some(bin_dir) = canon.parent()
    {
        let root = if bin_dir.file_name().is_some_and(|n| n == "bin") {
            bin_dir.parent().unwrap_or(bin_dir)
        } else {
            bin_dir
        };
        if !root.starts_with("/usr") && root != Path::new("/") {
            roots.push(root.to_path_buf());
        }
    }
    roots
}

fn filelist_arg(prefix: &str, value: &str) -> String {
    if value
        .chars()
        .any(|c| c.is_whitespace() || matches!(c, '"' | '\'' | '\\'))
    {
        let escaped = value.replace('\\', "\\\\").replace('"', "\\\"");
        format!("{prefix}\"{escaped}\"")
    } else {
        format!("{prefix}{value}")
    }
}

pub fn write_context(task: &Task, directory: &Path) -> Result<(), String> {
    let description = task.describe();
    std::fs::create_dir(directory).map_err(|e| e.to_string())?;
    if let Some(startup) = description.startup {
        let json = serde_json::to_vec(startup).map_err(|e| e.to_string())?;
        std::fs::write(directory.join("startup.json"), json).map_err(|e| e.to_string())?;
    }
    let system = description.transitions?;
    let temporal_names: Vec<_> = description
        .baseline
        .graph
        .contract()
        .temporal
        .iter()
        .map(|id| {
            let p = description.baseline.design.design.property(*id);
            if p.name.is_empty() {
                format!("property#{}", id.0)
            } else {
                p.name.clone()
            }
        })
        .collect();
    let transition_ids: Vec<_> = system
        .transitions
        .iter()
        .map(|t| t.id.to_string())
        .collect();
    let clocking = system.clocking_info(&description.baseline.design.design);
    let initial = match description.initial {
        InitialState::Sequence(seq) => format!(
            "startup sequence (see startup.json), uninitialized: {:?}",
            seq.uninitialized
        ),
        InitialState::AfterReset {
            signal,
            active_level,
        } => format!(
            "after reset pulse on {} (active {})",
            description.baseline.design.design.signal(*signal).name,
            u8::from(*active_level)
        ),
        InitialState::Symbolic => "SymbolicBits".into(),
        InitialState::Auto | InitialState::Declarations => "LanguageDefault".into(),
    };
    let mut text = format!(
        "Fixed target: {}\nFixed proof scope (vig_scope): {}\nInitial policy: {initial}\nExternal input domain: {:?}\nUndriven nets: {:?}\nTransitions: {}\nClock schedule: see index.json (\"clocking\")\n",
        description.target,
        description.scope,
        system.input_domain,
        system.net_semantics,
        transition_ids.join(", "),
    );
    if !system.racing_processes.is_empty() {
        let _ = writeln!(
            text,
            "Racing processes (vig_observe=\"schedule_before\", vig_of=\"<A>:<B>\"):"
        );
        for p in &system.racing_processes {
            let _ = writeln!(text, "  {} (cluster {})", p.label, p.cluster);
        }
    }
    if !temporal_names.is_empty() {
        let _ = writeln!(text, "Deferred temporal premises: {temporal_names:?}");
    }
    std::fs::write(directory.join("obligation.txt"), text).map_err(|e| e.to_string())?;
    let signals_tsv = render_signals_tsv(
        &description.baseline.design.design,
        &system,
        description.scope,
    );
    std::fs::write(directory.join("signals.tsv"), signals_tsv).map_err(|e| e.to_string())?;
    let mut sources = serde_json::Map::new();
    for (index, source) in description.request.source_files.iter().enumerate() {
        let bytes = std::fs::read(source).map_err(|e| e.to_string())?;
        let copy = format!("source-{index}.sv");
        std::fs::write(directory.join(&copy), bytes).map_err(|e| e.to_string())?;
        sources.insert(copy, serde_json::json!(source));
    }
    let mut filelist = String::new();
    for dir in &description.request.include_dirs {
        let _ = writeln!(filelist, "{}", filelist_arg("-I", dir));
    }
    let mut has_finite_replay = false;
    for define in &description.request.defines {
        if define == "FINITE_REPLAY" || define.starts_with("FINITE_REPLAY=") {
            has_finite_replay = true;
        }
        let _ = writeln!(filelist, "{}", filelist_arg("-D", define));
    }
    if !has_finite_replay {
        let _ = writeln!(filelist, "-DFINITE_REPLAY");
    }
    for param in &description.request.parameters {
        let _ = writeln!(filelist, "{}", filelist_arg("-G", param));
    }
    for source in &description.request.source_files {
        let _ = writeln!(filelist, "{}", filelist_arg("", source));
    }
    std::fs::write(directory.join("sim.f"), filelist).map_err(|e| e.to_string())?;
    let verilator = find_verilator().map(|p| p.to_string_lossy().into_owned());
    let mut index = serde_json::json!({
        "clocking": clocking,
        "scope": description.scope,
        "target": description.target,
        "top": description.request.top_modules,
        "sources": sources,
        "simulation": {
            "verilator": verilator,
            "filelist": "sim.f"
        }
    });
    for (name, values) in [
        ("include_dirs", &description.request.include_dirs),
        ("defines", &description.request.defines),
        ("parameters", &description.request.parameters),
    ] {
        if !values.is_empty() {
            index[name] = serde_json::json!(values);
        }
    }
    std::fs::write(
        directory.join("index.json"),
        serde_json::to_vec(&index).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())
}

fn format_vir_type(ty: &VirType, depth: usize) -> String {
    match ty {
        VirType::Void => "void".into(),
        VirType::String => "string".into(),
        VirType::Integral {
            width,
            signed,
            four_state,
        } => {
            let base = if *four_state { "logic" } else { "bit" };
            let sign = if *signed { " signed" } else { "" };
            if width.get() == 1 {
                format!("{base}{sign}")
            } else {
                format!("{base}{sign}[{}:0]", width.get() - 1)
            }
        }
        VirType::PackedArray {
            element,
            range,
            signed,
        } => {
            let mut dims = vec![format!("[{}:{}]", range.left, range.right)];
            let mut cur = element.as_ref();
            while let VirType::PackedArray { element, range, .. } = cur {
                dims.push(format!("[{}:{}]", range.left, range.right));
                cur = element.as_ref();
            }
            let sign = if *signed { " signed" } else { "" };
            match cur {
                VirType::Integral {
                    width, four_state, ..
                } => {
                    let base = if *four_state { "logic" } else { "bit" };
                    if width.get() > 1 {
                        dims.push(format!("[{}:0]", width.get() - 1));
                    }
                    format!("{base}{sign}{}", dims.concat())
                }
                other => format!(
                    "{}{sign}{}",
                    format_vir_type(other, depth + 1),
                    dims.concat()
                ),
            }
        }
        VirType::FixedArray { element, range } => {
            format!(
                "unpacked[{}:{}] of {}",
                range.left,
                range.right,
                format_vir_type(element, depth + 1)
            )
        }
        VirType::PackedAggregate {
            kind,
            width,
            signed,
            fields,
            ..
        } => {
            let kw = match kind {
                crate::vir::PackedAggregateKind::Struct => "packed struct",
                crate::vir::PackedAggregateKind::Union => "packed union",
            };
            let sign = if *signed { " signed" } else { "" };
            let header = format!("{kw}{sign}({})", width.get());
            format_fields(&header, fields, depth)
        }
        VirType::UnpackedStruct { fields } => format_fields("struct", fields, depth),
    }
}

fn format_fields(header: &str, fields: &[crate::vir::RecordField], depth: usize) -> String {
    if depth >= 2 || fields.is_empty() {
        return format!("{header}({} fields)", fields.len());
    }
    const MAX_FIELDS: usize = 24;
    let mut out = format!("{header}{{");
    for (i, field) in fields.iter().take(MAX_FIELDS).enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{}:{}",
            field.name,
            format_vir_type(&field.ty, depth + 1)
        );
    }
    if fields.len() > MAX_FIELDS {
        let _ = write!(out, ",+{}", fields.len() - MAX_FIELDS);
    }
    out.push('}');
    out
}

fn render_signals_tsv(design: &Design, system: &TransitionSystem, scope: &str) -> String {
    let scope_name = scope.trim_matches('"');
    let scope_prefix = if scope_name.is_empty() {
        None
    } else {
        Some(format!("{scope_name}."))
    };
    let inputs: HashSet<_> = system.inputs.iter().map(|i| i.signal).collect();
    let regs: HashSet<_> = system.updates.iter().map(|u| u.signal).collect();
    let mut rows: Vec<(String, &'static str, String)> = design
        .signals()
        .iter()
        .filter(|sig| design.scope(sig.scope).kind != ScopeKind::Package)
        .map(|sig| {
            let full = qualified_name(design, sig.scope, &sig.name);
            let path = scope_prefix
                .as_deref()
                .and_then(|p| full.strip_prefix(p))
                .map(str::to_owned)
                .unwrap_or(full);
            let kind = if inputs.contains(&sig.id) {
                "in"
            } else if regs.contains(&sig.id) {
                "reg"
            } else if matches!(sig.storage, SignalStorage::Net(_)) {
                "wire"
            } else {
                "var"
            };
            (path, kind, format_vir_type(&sig.ty, 0))
        })
        .collect();
    rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
    let mut out = format!("# scope={scope_name}\tcolumns: path\\tkind(in|reg|wire|var)\\ttype\n");
    for (path, kind, ty) in rows {
        let _ = writeln!(out, "{path}\t{kind}\t{ty}");
    }
    out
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

/// Pin each parent directory before resolving its child. A canonicalize-then-open
/// check alone would let a concurrent rename redirect a later component lookup.
pub(crate) fn read_confined(workspace: &Path, relative: &Path) -> Result<String, String> {
    use std::{
        os::{fd::AsRawFd, unix::fs::OpenOptionsExt},
        path::Component,
    };
    let open_dir = |p: &Path| {
        std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(p)
            .map_err(|e| e.to_string())
    };
    let mut dir = open_dir(workspace)?;
    let mut components = relative
        .components()
        .filter(|c| *c != Component::CurDir)
        .peekable();
    while let Some(component) = components.next() {
        let Component::Normal(name) = component else {
            return Err("expected a workspace-relative candidate path without '..'".into());
        };
        let path = PathBuf::from(format!("/proc/self/fd/{}", dir.as_raw_fd())).join(name);
        if components.peek().is_none() {
            return read_candidate(&path);
        }
        dir = open_dir(&path)?;
    }
    Err("empty candidate path".into())
}
