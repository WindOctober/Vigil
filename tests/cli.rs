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
fn malformed_model_contents_are_rejected() {
    let inputs = Inputs::new("module simple; endmodule\n");
    fs::write(&inputs.model, [0xff, 0x00, 0xfe]).unwrap();
    assert!(!inputs.command().output().unwrap().status.success());
    fs::write(&inputs.model, "module incomplete;").unwrap();
    assert!(!inputs.command().output().unwrap().status.success());
}
