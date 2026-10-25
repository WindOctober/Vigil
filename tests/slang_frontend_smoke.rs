//! Frontend-only checks. These do not execute RTL or prove properties.
use std::path::PathBuf;
use std::process::Command;

fn elaborate_fixture(top: &str) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let slang = std::env::var_os("SLANG_ROOT")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .map(|path| path.join("bin/slang"))
        .unwrap_or_else(|| PathBuf::from("slang"));
    let output = Command::new(&slang)
        .args(["--std", "1800-2023", "--top", top])
        .arg(root.join("tests/fixtures").join(format!("{top}.sv")))
        .current_dir(&root)
        .output()
        .unwrap_or_else(|error| {
            panic!(
                "cannot run {}: {error}; install Slang on PATH or set SLANG_ROOT",
                slang.display()
            )
        });
    assert!(
        output.status.success(),
        "Slang rejected {top}:\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn slang_elaborates_asynchronous_reset() {
    elaborate_fixture("asynchronous_reset");
}

#[test]
fn slang_elaborates_two_clock_rtl() {
    elaborate_fixture("two_clock_smoke");
}

#[test]
fn slang_elaborates_temporal_assertions() {
    elaborate_fixture("assertion_semantics");
}
