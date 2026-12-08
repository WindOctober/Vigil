mod common;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use vigil::ffi::CompileRequest;
use vigil::initialization::InitialState;
use vigil::llm::{Config, session};
use vigil::solver::{Config as SolverConfig, Portfolio};
use vigil::verification::task::Task;

fn request() -> (tempfile::TempDir, CompileRequest) {
    common::source_request(
        &CompileRequest {
            allow_hierarchical_const: false,
            source_files: vec![format!(
                "{}/tests/fixtures/liveness.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            include_dirs: vec![],
            defines: vec![],
            top_modules: vec!["progress".into()],
            parameters: vec![],
        },
        &common::progress_environment("always_comb Enabled: assume (rst_n);", true),
    )
}
fn problem() -> (tempfile::TempDir, Task) {
    let (source, request) = request();
    let problem = Task::new(
        request,
        "Goal_A".into(),
        InitialState::Declarations,
        vec!["clk".into()],
        Default::default(),
    )
    .unwrap();
    (source, problem)
}
fn solver() -> Portfolio {
    Portfolio::new(SolverConfig::new(env!("CARGO_BIN_EXE_vigil"))).unwrap()
}
fn candidate(rank: &str) -> String {
    format!(
        r#"(* vig_target="Goal_A" *) module Model;
    function automatic logic [2:0] distance(input logic [2:0] state);
        return 3'd4 - state;
    endfunction
    (* vig_node, vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge, vig_from="Any", vig_to="Any", vig_transitions="T0" *)
    property Step; 1'b1; endproperty
    (* vig_rank, vig_region="Any" *) property Distance; {rank}; endproperty
endmodule"#
    )
}
fn mock(body: &str) -> (tempfile::TempDir, Config) {
    let dir = tempfile::tempdir().unwrap();
    let script = dir.path().join("codex");
    std::fs::write(
        &script,
        format!("#!/bin/sh\nset -eu\ncat > prompt.txt\n{body}\n"),
    )
    .unwrap();
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o700)).unwrap();
    let config = Config::default().with_executable(script).unwrap();
    (dir, config)
}

fn check(problem: &Task, source: &str, solver: &Portfolio) -> session::CheckResult {
    match problem.check_coverage(source, solver) {
        Ok(report) => session::CheckResult {
            accepted: report.verdict == vigil::verification::Verdict::Proven,
            feedback: vigil::reporting::coverage(&report),
        },
        Err(error) => session::CheckResult {
            accepted: false,
            feedback: serde_json::json!({"error":error}),
        },
    }
}

fn checks(report: &serde_json::Value) -> Vec<serde_json::Value> {
    std::fs::read_to_string(report["checks_path"].as_str().unwrap())
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn graph_coverage_is_independent_of_the_target_property_and_rank() {
    let (_source, problem) = problem();
    let bad_rank = candidate("3'd0");
    let good_rank = candidate("distance(3'(q))");
    for source in [&bad_rank, &good_rank] {
        let result = check(&problem, source, &solver());
        assert!(result.accepted);
        assert_eq!(result.feedback["component"], "abstraction_coverage");
        assert_eq!(result.feedback["property_proved"], false);
    }
    let no_edges = good_rank.replace("vig_transitions=\"T0\"", "vig_transitions=\"none\"");
    assert!(!check(&problem, &no_edges, &solver()).accepted);
}

#[test]
fn native_candidates_cannot_change_target_environment_or_hardware() {
    let (_source, p) = problem();
    let good = candidate("distance(3'(q))");
    for member in [
        "(* vig_assume *) property Cheat; 1'b0; endproperty",
        "(* vig_initial_assume *) property Cheat; 1'b0; endproperty",
        "always_comb assume (1'b0);",
        "initial q = 0;",
        "logic extra;",
        "function automatic logic f(input logic a=q); return a; endfunction",
        "function automatic logic f(input logic a); return q[0]; endfunction",
    ] {
        assert!(
            p.lower(&good.replace("endmodule", &format!("{member}\nendmodule")))
                .is_err(),
            "{member}"
        );
    }
    assert!(p.lower(&good.replace("Goal_A", "Missing")).is_err());
    assert!(
        p.lower(&format!("`include \"anything.sv\"\n{good}"))
            .is_err()
    );
    assert!(
        p.lower(&good.replace("module Model;", "module Model #(parameter X=1);"))
            .is_err()
    );
    assert!(
        p.lower(&good.replace("3'd4 - state", "(state = 0)"))
            .is_err()
    );
}

#[test]
fn fixed_rtl_stays_pinned_until_a_new_task_is_created() {
    let (_source, req) = request();
    let p = Task::new(
        req.clone(),
        "Goal_A".into(),
        InitialState::Declarations,
        vec!["clk".into()],
        Default::default(),
    )
    .unwrap();
    let cert = candidate("distance(3'(q))");
    let before = p.lower(&cert).unwrap();
    let source = &req.source_files[0];
    let original = std::fs::read_to_string(source).unwrap();
    std::fs::write(
        source,
        original.replace("assume (rst_n)", "assume (!rst_n)"),
    )
    .unwrap();
    assert_eq!(p.lower(&cert).unwrap(), before);
    let fresh = Task::new(
        req,
        "Goal_A".into(),
        InitialState::Declarations,
        vec!["clk".into()],
        Default::default(),
    )
    .unwrap();
    assert_ne!(
        fresh.lower(&cert).unwrap().design.design,
        before.design.design
    );
}

#[test]
fn an_agent_can_edit_sva_and_call_the_host_checker() {
    let good = candidate("distance(3'(q))");
    let bad = good.replace("vig_transitions=\"T0\"", "vig_transitions=\"none\"");
    let body = format!(
        r#"
test ! -e candidate.txt
cat > candidate.txt <<'CERT'
{bad}
CERT
check=$(sed -n '/^Checker command:$/{{n;p;}}' prompt.txt)
sh -c "$check" > failed.json && exit 70
cat > candidate.txt <<'CERT'
{good}
CERT
sh -c "$check" > passed.json
"#
    );
    let (_mock, config) = mock(&body);
    let dir = tempfile::tempdir().unwrap();
    let report = serde_json::to_value(
        session::run(
            "Propose a graph; only abstraction coverage is checked.",
            &config,
            &mut |source| check(&problem().1, source, &solver()),
            Path::new(env!("CARGO_BIN_EXE_vigil")),
            &dir.path().join("run"),
            1025,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(report["accepted"], true, "{report}");
    let checks = checks(&report);
    assert_eq!(checks.len(), 2);
    assert_eq!(checks[0]["accepted"], false);
    assert_eq!(checks[1]["accepted"], true);
    assert!(report["agent_error"].is_null(), "{report}");
    let accepted = std::fs::read_to_string(report["certificate"].as_str().unwrap()).unwrap();
    assert!(check(&problem().1, &accepted, &solver()).accepted);
}

#[test]
fn acceptance_saves_only_submitted_bytes_not_workspace_edits_or_agent_reports() {
    let good = candidate("distance(3'(q))");
    let bad = good.replace("vig_transitions=\"T0\"", "vig_transitions=\"none\"");
    let body = format!(
        r#"
cat > submitted.sva <<'CERT'
{good}
CERT
cat > candidate.txt <<'CERT'
{bad}
CERT
echo '{{"verdict":"CoverageFailed"}}' > report.json
check=$(sed -n '/^Checker command:$/{{n;s/candidate.txt$/submitted.sva/p;}}' prompt.txt)
sh -c "$check"
"#
    );
    let (_mock, config) = mock(&body);
    let dir = tempfile::tempdir().unwrap();
    let report = serde_json::to_value(
        session::run_turn(
            "Propose a graph; only abstraction coverage is checked.",
            &config,
            &mut |source| check(&problem().1, source, &solver()),
            Path::new(env!("CARGO_BIN_EXE_vigil")),
            &dir.path().join("run"),
            2,
            vigil::llm::codex::Turn::Start,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(checks(&report)[0]["accepted"], true);
    assert_eq!(report["accepted"], true);
    assert_eq!(
        std::fs::read_to_string(report["certificate"].as_str().unwrap()).unwrap(),
        format!("{good}\n")
    );
}

#[test]
fn solver_failure_and_missing_final_file_never_prove() {
    let mut cfg = SolverConfig::new("/nonexistent/solver");
    cfg.timeout = std::time::Duration::from_millis(10);
    let solver = Portfolio::new(cfg).unwrap();
    assert!(!check(&problem().1, &candidate("distance(3\'(q))"), &solver).accepted);
    let (_mock, config) = mock("echo 'I proved it'");
    let dir = tempfile::tempdir().unwrap();
    let report = serde_json::to_value(
        session::run(
            "Propose a graph; only abstraction coverage is checked.",
            &config,
            &mut |source| check(&problem().1, source, &solver),
            Path::new(env!("CARGO_BIN_EXE_vigil")),
            &dir.path().join("run"),
            2,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(report["accepted"], false);
}

#[test]
fn symlink_candidates_are_rejected() {
    let dir = tempfile::tempdir().unwrap();
    std::os::unix::fs::symlink("/dev/null", dir.path().join("candidate.txt")).unwrap();
    assert!(vigil::workspace::read_candidate(&dir.path().join("candidate.txt")).is_err());
}

#[test]
fn cyber_flag_fallback_uses_clean_isolated_workspace_and_mailbox() {
    let good = candidate("distance(3'(q))");
    let bad = good.replace("vig_transitions=\"T0\"", "vig_transitions=\"none\"");
    // First attempt (primary-model) writes scratch + submits a bad candidate, then gets cyber-flagged.
    // Fallback attempt (fallback-model) verifies clean workspace, empty .checks mailbox, same relative depth, and succeeds.
    let body = format!(
        r#"
model=""
while [ "$#" -gt 0 ]; do
    if [ "$1" = "--model" ]; then model="$2"; shift 2; continue; fi
    shift
done
check=$(sed -n '/^Checker command:$/{{n;p;}}' prompt.txt)
if [ "$model" = "primary-model" ]; then
    echo "stale draft" > scratch.txt
    cat > candidate.txt <<'CERT'
{bad}
CERT
    sh -c "$check" > failed.json && exit 70
    echo "This content was flagged for possible cybersecurity risk." >&2
    exit 1
fi
test "$model" = "fallback-model"
test ! -e scratch.txt
test ! -e candidate.txt
test "$(basename "$PWD")" = "proof-fallback"
test "$(ls -A .checks | wc -l)" -eq 0
cat > candidate.txt <<'CERT'
{good}
CERT
sh -c "$check" > passed.json
"#
    );
    let (_mock, config) = mock(&body);
    let config = config
        .with_model("primary-model".into())
        .unwrap()
        .with_fallback_model(Some("fallback-model".into()))
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let report = serde_json::to_value(
        session::run(
            "Propose a graph; only abstraction coverage is checked.",
            &config,
            &mut |source| check(&problem().1, source, &solver()),
            Path::new(env!("CARGO_BIN_EXE_vigil")),
            &dir.path().join("run"),
            2,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(report["accepted"], true, "{report}");
    assert_eq!(report["fallback_from"], "primary-model", "{report}");
    assert_eq!(report["model"], "fallback-model", "{report}");
    assert!(dir.path().join("run/proof/scratch.txt").exists());
    assert!(!dir.path().join("run/proof-fallback/scratch.txt").exists());
}
