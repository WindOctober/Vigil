//! Frontend-only checks. These do not execute RTL or prove properties.
use std::path::PathBuf;
use vigil::ffi::{CompileRequest, compile};

fn elaborate_fixture(top: &str) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let result = compile(&CompileRequest {
        source_files: vec![
            root.join("tests/fixtures")
                .join(format!("{top}.sv"))
                .to_string_lossy()
                .into_owned(),
        ],
        include_dirs: Vec::new(),
        defines: Vec::new(),
        top_modules: vec![top.to_owned()],
        parameters: Vec::new(),
    })
    .unwrap_or_else(|error| panic!("Slang FFI rejected {top}: {error}"));
    assert!(
        result.slang_version.starts_with("12.0"),
        "unexpected Slang version: {}",
        result.slang_version
    );
    assert!(result.ok, "Slang rejected {top}:\n{:?}", result.diagnostics);
    assert_eq!(result.top_instance_count, 1);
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
