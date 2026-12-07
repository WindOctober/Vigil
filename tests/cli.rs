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
        command
            .arg(&self.source)
            .arg(&self.model)
            .args(["--clock", "clk"]);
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
fn native_portfolio_checks_consistency_without_exporting_smt() {
    let inputs = Inputs::new(
        "module top(input logic clk, enable, output logic q); always_ff @(posedge clk) if (enable) q <= ~q; endmodule",
    );
    let output = inputs.command().arg("--check-transition").output().unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    assert!(stdout(&output).contains("Transition consistency: Sat"));
    assert!(stdout(&output).contains("not a property proof"));
    for name in ["bitwuzla:", "cvc5:", "z3:"] {
        assert!(stderr(&output).contains(name));
    }
}

#[test]
fn abstraction_verification_reports_coverage_and_rejects_an_incomplete_graph() {
    let inputs = Inputs::new(
        "module top(input logic clk, enable, output logic q); always_ff @(posedge clk) if (enable) q <= ~q; endmodule",
    );
    let output = inputs
        .command()
        .arg("--verify-abstraction")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    assert!(stdout(&output).contains("Abstraction over-approximation: Proven"));
    assert!(stdout(&output).contains("liveness not checked"));
    assert!(stdout(&output).contains("[T0] AnyState successor coverage"));
    fs::write(
        &inputs.model,
        include_str!("fixtures/abstraction.sva").replace(
            "property AnyStep;\n        1'b1;",
            "property AnyStep;\n        1'b0;",
        ),
    )
    .unwrap();
    let output = inputs
        .command()
        .arg("--verify-abstraction")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(stdout(&output).contains("CoverageFailed"));
    assert!(stdout(&output).contains("Before q"));
    assert!(stdout(&output).contains("After q"));
}

#[test]
fn concrete_catalog_exposes_the_full_step_and_shared_updates_without_solving() {
    let inputs = Inputs::new(
        "module top(input logic clk, enable, output logic q); always_ff @(posedge clk) if (enable) q <= ~q; endmodule",
    );
    let output = inputs.command().arg("--show-transitions").output().unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    let text = stdout(&output);
    assert!(text.contains("T0: S0 -> S0; relation="));
    assert!(
        !text.contains("T1: S0"),
        "if branches must not create concrete edges"
    );
    assert!(text.contains("q: before="));
    assert!(text.contains("Input clk:"));
    assert!(!text.contains("Transition consistency:"));
    assert!(!text.contains("(check-sat)"));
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
fn cli_defers_symbolic_loops_until_transition_construction_and_respects_elaboration() {
    let inputs = Inputs::new(
        "module selected #(parameter bit ENABLE = 1)(input bit clk, input int bound, output int q);\n\
         if (ENABLE) always @(posedge clk) for (int i=0; i<bound; i++) q <= i;\n\
         endmodule\n",
    );
    let output = inputs
        .command()
        .arg("--top")
        .arg("selected")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    let output = inputs
        .command()
        .args(["--top", "selected", "--check-transition"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        stderr(&output).contains("symbolic for condition"),
        "{}",
        stderr(&output)
    );
    let output = inputs
        .command()
        .arg("--top")
        .arg("selected")
        .arg("-GENABLE=0")
        .arg("--check-transition")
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
