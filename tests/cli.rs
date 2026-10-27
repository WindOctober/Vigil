use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct Inputs {
    directory: PathBuf,
    source: PathBuf,
    model: PathBuf,
}

impl Inputs {
    fn new(source: &str) -> Self {
        let directory = std::env::temp_dir().join(format!(
            "vigil-cli-{}-{}",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let source_path = directory.join("design with spaces.sv");
        let model = directory.join("model with spaces.sva");
        fs::write(&source_path, source).unwrap();
        fs::write(&model, include_str!("fixtures/abstraction.sva")).unwrap();
        Self {
            directory,
            source: source_path,
            model,
        }
    }

    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_vigil"));
        command.arg(&self.source).arg(&self.model);
        command
    }
}

impl Drop for Inputs {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.directory).unwrap();
    }
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn help_and_required_arguments() {
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--help")
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(stdout(&output).contains("SOURCE.sv"));
    assert!(stdout(&output).contains("MODEL.sva"));
    assert!(
        !Command::new(env!("CARGO_BIN_EXE_vigil"))
            .output()
            .unwrap()
            .status
            .success()
    );
}

#[test]
fn valid_inputs_are_compiled_through_the_ffi() {
    let inputs = Inputs::new("module unresolved; endmodule\n");
    let output = inputs.command().output().unwrap();
    assert!(output.status.success());
    assert!(!stderr(&output).contains("Slang FFI frontend is not connected"));
    assert!(stdout(&output).contains("1 nodes, 1 edges (not yet proved)"));
}

#[test]
fn include_directories_and_defines_are_forwarded_to_the_ffi() {
    let inputs = Inputs::new("module configured; endmodule\n");
    let include = inputs.directory.join("include files");
    fs::create_dir(&include).unwrap();
    let output = inputs
        .command()
        .arg("-I")
        .arg(&include)
        .arg("-DWIDTH=8")
        .output()
        .unwrap();
    assert!(output.status.success());
}

#[test]
fn invalid_systemverilog_is_rejected_by_the_ffi() {
    let inputs = Inputs::new("module broken (\n");
    let output = inputs.command().output().unwrap();
    assert!(!output.status.success());
    assert!(!stderr(&output).is_empty());
}

#[test]
fn analysis_errors_produce_a_failing_cli_exit_status() {
    let inputs = Inputs::new(include_str!("fixtures/analysis_boundaries.sv"));
    for top in ["analysis_always", "analysis_uwire", "analysis_clock"] {
        let output = inputs.command().args(["--top", top]).output().unwrap();
        assert!(!output.status.success(), "CLI accepted {top}");
        assert!(stderr(&output).contains("error:"), "{}", stderr(&output));
    }
    let output = inputs
        .command()
        .args(["--top", "analysis_clock_explicit"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
}

#[test]
fn cli_applies_top_parameters_before_lowering_and_rejects_unsupported_active_code() {
    let inputs = Inputs::new(
        "module selected #(parameter bit ENABLE = 1);\n\
         if (ENABLE) initial for (int i = 0; i < 2; i++) begin end\n\
         endmodule\n",
    );
    let output = inputs
        .command()
        .arg("--top")
        .arg("selected")
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(stderr(&output).contains("ForLoop"), "{}", stderr(&output));
    let output = inputs
        .command()
        .arg("--top")
        .arg("selected")
        .arg("-GENABLE=0")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
}

#[test]
fn missing_include_directory_is_rejected() {
    let inputs = Inputs::new("module configured; endmodule\n");
    let output = inputs
        .command()
        .arg("-I")
        .arg(inputs.directory.join("missing"))
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(stderr(&output).contains("include directory does not exist"));
}

#[test]
fn missing_model_and_wrong_extensions_are_rejected() {
    let inputs = Inputs::new("module simple; endmodule\n");
    fs::remove_file(&inputs.model).unwrap();
    let output = inputs.command().output().unwrap();
    assert!(!output.status.success());
    assert!(stderr(&output).contains("input is not a regular file"));
    let wrong = inputs.directory.join("model.txt");
    fs::write(&wrong, "").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg(&inputs.source)
        .arg(wrong)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(stderr(&output).contains("expected a .sva file"));
}

#[test]
fn model_contents_are_checked_and_legacy_extension_is_rejected() {
    let inputs = Inputs::new("module simple; endmodule\n");
    fs::write(&inputs.model, [0xff, 0x00, 0xfe]).unwrap();
    assert!(!inputs.command().output().unwrap().status.success());
    fs::write(&inputs.model, "module incomplete;").unwrap();
    assert!(!inputs.command().output().unwrap().status.success());
    let old = inputs.directory.join("model.vig");
    fs::write(&old, include_str!("fixtures/abstraction.sva")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg(&inputs.source)
        .arg(old)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(stderr(&output).contains("expected a .sva file"));
}
