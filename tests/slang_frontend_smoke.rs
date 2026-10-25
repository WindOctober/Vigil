//! Frontend-only checks. These do not execute RTL or prove properties.
use std::path::PathBuf;
use std::process::Command;

fn elaborate_fixture(top: &str) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let slang_root = std::env::var_os("SLANG_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("tools/slang-v11.0"));
    let slang = slang_root.join("bin/slang");
    let output = Command::new(&slang)
        .args(["--std", "1800-2023", "--top", top])
        .arg(root.join("tests/fixtures").join(format!("{top}.sv")))
        .current_dir(&root)
        .output()
        .unwrap_or_else(|error| panic!("cannot run {}: {error}", slang.display()));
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
