use serde_json::{Value, json};
use std::{fs, os::unix::fs::PermissionsExt, path::Path, sync::Arc, time::Duration};
use vigil::{
    ffi::CompileRequest,
    initialization::InitialState,
    llm::{Config, codex::Turn, session},
    logic::{Contract, agent, reduction, spot::Spot},
    solver::{Backend, Config as SolverConfig, Portfolio, SolverCache, Status},
    verification::task::{LivenessError, Task},
};

const THREAD: &str = "01234567-0123-4567-89ab-0123456789ab";
const VIGIL: &str = env!("CARGO_BIN_EXE_vigil");

fn mock(root: &Path, script: &str) -> Config {
    std::fs::create_dir(root.join("tools")).unwrap();
    let path = root.join("tools/mock-codex");
    fs::write(
        &path,
        format!(
            r#"#!/bin/sh
set -eu
cat >/dev/null
echo '{{"type":"thread.started","thread_id":"{THREAD}"}}'
wait_for_reply() {{
    while test ! -f ".checks/response-$1.json"; do sleep 0.01; done
}}
submit() {{
    printf '%s\n' "$2" > ".checks/.pending-$1"
    mv ".checks/.pending-$1" ".checks/request-$1.txt"
    wait_for_reply "$1"
}}
{script}
"#
        ),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    Config::default()
        .with_executable(path)
        .unwrap()
        .with_limits(Duration::from_secs(30), 1024 * 1024, 1024 * 1024)
        .unwrap()
}

fn responses(dir: &Path, count: usize) -> Vec<Value> {
    (0..count)
        .map(|i| {
            let path = dir.join(format!("proof/.checks/response-{i}.json"));
            serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
        })
        .collect()
}

#[test]
fn frontend_requests_leave_all_formal_checks_and_save_distinct_snapshots() {
    let dir = tempfile::tempdir().unwrap();
    let config = mock(
        dir.path(),
        "submit 0 syntax
         submit 1 binding
         submit 2 solver
         submit 3 coverage
         submit 4 exhausted
         printf final > candidate.txt",
    );
    let run = dir.path().join("run");
    let report = session::run(
        "Test mailbox accounting.",
        &config,
        &mut |source| session::CheckResult {
            accepted: false,
            feedback: match source.trim() {
                "syntax" | "binding" => json!({"frontend_error":true,"error":source.trim()}),
                "solver" => json!({"error":"query node limit"}),
                "coverage" => json!({"coverage":"CoverageFailed"}),
                "final" => json!({"error":"fresh final check"}),
                _ => panic!("unexpected check of {source}"),
            },
        },
        Path::new(VIGIL),
        &run,
        2,
    )
    .unwrap();
    assert!(report.agent_error.is_none(), "{:?}", report.agent_error);
    let replies = responses(&run, 5);
    let log = fs::read_to_string(report.checks_path).unwrap();
    let logged: Vec<Value> = log
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(logged, replies[..4]);
    for (i, (source, formal, frontend)) in [
        ("syntax", 2, 1),
        ("binding", 2, 0),
        ("solver", 1, 0),
        ("coverage", 0, 0),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(replies[i]["budget_charged"], i >= 2);
        assert_eq!(replies[i]["remaining_checks"], formal);
        assert_eq!(replies[i]["remaining_frontend_retries"], frontend);
        assert_eq!(
            fs::read_to_string(run.join(format!("check-{i:03}.txt"))).unwrap(),
            format!("{source}\n")
        );
    }
    assert_eq!(replies[4]["feedback"]["error"], "check budget exhausted");
    assert!(!run.join("check-004.txt").exists());
}

#[test]
fn descriptions_and_frontend_errors_share_one_bounded_retry_allowance() {
    let dir = tempfile::tempdir().unwrap();
    let config = mock(
        dir.path(),
        "submit 0 describe
         submit 1 frontend
         submit 2 frontend
         ln -s /dev/null .checks/request-3.txt
         wait_for_reply 3
         submit 4 exhausted",
    );
    let run = dir.path().join("run");
    let mut submissions = 0;
    let report = session::run(
        "Test frontend exhaustion.",
        &config,
        &mut |source| {
            submissions += 1;
            session::CheckResult {
                accepted: false,
                feedback: match source.trim() {
                    "describe" => json!({"describe_only":true}),
                    "frontend" => json!({"frontend_error":true, "error":"failed to bind"}),
                    other => panic!("unexpected submission: {other}"),
                },
            }
        },
        Path::new(VIGIL),
        &run,
        2,
    )
    .unwrap();
    assert!(report.agent_error.is_none(), "{:?}", report.agent_error);
    assert_eq!(submissions, 3);
    let replies = responses(&run, 5);
    for (i, (charged, remaining)) in [(false, 2), (false, 2), (true, 1), (true, 0)]
        .into_iter()
        .enumerate()
    {
        assert_eq!(replies[i]["budget_charged"], charged);
        assert_eq!(replies[i]["remaining_checks"], remaining);
    }
    assert!(replies[3]["feedback"]["frontend_error"].is_null());
    assert_eq!(replies[4]["feedback"]["error"], "check budget exhausted");
}

#[test]
fn terminal_turn_stops_with_the_submitted_bytes_and_no_duplicate_check() {
    for turn in [Turn::Ephemeral, Turn::Start, Turn::Resume(THREAD)] {
        let dir = tempfile::tempdir().unwrap();
        let config = mock(
            dir.path(),
            &format!(
                "printf 'State0\\n' > candidate.txt\n'{VIGIL}' --check-candidate .checks candidate.txt\nsleep 60"
            ),
        );
        let run = dir.path().join("run");
        let mut calls = 0;
        let started = std::time::Instant::now();
        let report = session::run_turn(
            "Test terminal turn.",
            &config,
            &mut |source| {
                calls += 1;
                assert_eq!(source, "State0\n");
                // Simulate a workspace edit while the host is checking its snapshot.
                fs::write(run.join("proof/candidate.txt"), "not verified").unwrap();
                session::CheckResult {
                    accepted: true,
                    feedback: json!({"check":calls}),
                }
            },
            Path::new(VIGIL),
            &run,
            2,
            turn,
        )
        .unwrap();
        assert!(started.elapsed() < Duration::from_secs(2));
        assert_eq!(calls, 1);
        assert!(report.accepted && report.agent_error.is_none());
        assert_eq!(report.final_check.feedback["check"], 1);
        assert_eq!(fs::read(run.join("accepted.txt")).unwrap(), b"State0\n");
        let logged: Value = serde_json::from_slice(&fs::read(report.checks_path).unwrap()).unwrap();
        let reply = run.join(format!(
            "proof/.checks/response-{}.json",
            logged["request_id"].as_str().unwrap()
        ));
        assert_eq!(
            serde_json::from_slice::<Value>(&fs::read(reply).unwrap()).unwrap(),
            logged
        );
        assert_eq!(logged["accepted"], true);
    }
}

#[test]
fn start_turn_checks_final_edit_after_rejection_even_on_agent_error() {
    for exit in [0, 1] {
        let dir = tempfile::tempdir().unwrap();
        let config = mock(
            dir.path(),
            &format!("submit 0 Invalid\nprintf Step > candidate.txt\nexit {exit}"),
        );
        let run = dir.path().join("run");
        let mut calls = 0;
        let report = session::run_turn(
            "Test resumable turn.",
            &config,
            &mut |source| {
                calls += 1;
                session::CheckResult {
                    accepted: source == "Step",
                    feedback: json!(calls),
                }
            },
            Path::new(VIGIL),
            &run,
            2,
            Turn::Start,
        )
        .unwrap();
        assert_eq!(report.thread_id.as_deref(), Some(THREAD));
        assert_eq!(report.agent_error.is_some(), exit != 0);
        assert!(report.accepted);
        assert_eq!(report.final_check.feedback, 2);
        assert_eq!(fs::read(run.join("accepted.txt")).unwrap(), b"Step");
    }
}

#[test]
fn final_only_frontend_failures_resume_with_a_bounded_allowance() {
    let dir = tempfile::tempdir().unwrap();
    let config = mock(dir.path(), "printf broken > candidate.txt");
    let run = dir.path().join("run");
    let mut checks = 0;
    let report = session::run_turn(
        "Test final-only retries.",
        &config,
        &mut |_| {
            checks += 1;
            session::CheckResult {
                accepted: false,
                feedback: json!({"frontend_error":true,"error":"é".repeat(2000)}),
            }
        },
        Path::new(VIGIL),
        &run,
        9,
        Turn::Start,
    )
    .unwrap();
    assert!(!report.accepted);
    assert!(report.agent_error.is_none(), "{:?}", report.agent_error);
    assert_eq!(checks, 9 + 8);
    let prompt = fs::read_to_string(run.join("retry-08/prompt.md")).unwrap();
    assert!(prompt.contains("Remaining checks: 9. Remaining frontend retries: 0."));
    let prompt = fs::read_to_string(run.join("retry-16/prompt.md")).unwrap();
    assert!(prompt.contains("Remaining checks: 1. Remaining frontend retries: 0."));
    assert!(!prompt.contains("Checker command:"));
    let (inline, path) = prompt
        .split_once("Host feedback:\n")
        .unwrap()
        .1
        .split_once("\nFull evidence: ")
        .unwrap();
    assert_eq!(
        inline
            .strip_suffix("\n... (truncated)")
            .unwrap()
            .chars()
            .count(),
        1500
    );
    let feedback: Value =
        serde_json::from_slice(&fs::read(run.join("proof").join(path)).unwrap()).unwrap();
    assert_eq!(feedback["error"], "é".repeat(2000));
    assert!(!run.join("retry-17").exists());
}

fn spot() -> Spot {
    Spot {
        executable: std::env::var_os("VIGIL_SPOT_BIN")
            .expect("set VIGIL_SPOT_BIN")
            .into(),
        timeout: Duration::from_secs(10),
    }
}

#[test]
fn reduction_agent_exempts_json_errors_but_not_failed_equivalence() {
    let dir = tempfile::tempdir().unwrap();
    let config = mock(
        dir.path(),
        r#"submit 0 '{'
           submit 1 '{"target":"F G p","assumptions":"True"}'
           cp .checks/request-1.txt candidate.txt"#,
    );
    let contract = Contract {
        clock_assumptions: vec![],
        target: "G F p".parse().unwrap(),
        assumptions: "True".parse().unwrap(),
    };
    let run = dir.path().join("run");
    let report = agent::run(&contract, &Value::Null, &config, &spot(), &run, 1).unwrap();
    assert!(report.agent_error.is_none(), "{:?}", report.agent_error);
    let replies = responses(&run, 2);
    assert_eq!(replies[0]["feedback"]["frontend_error"], true);
    assert_eq!(replies[0]["budget_charged"], false);
    assert!(replies[1]["feedback"]["frontend_error"].is_null());
    assert_eq!(replies[1]["budget_charged"], true);
    assert_eq!(replies[1]["accepted"], false);
}

fn task(design: &Path) -> Task {
    Task::new(
        CompileRequest {
            source_files: vec![design.to_str().unwrap().into()],
            allow_hierarchical_const: false,
            include_dirs: vec![],
            defines: vec![],
            top_modules: vec!["dut".into()],
            parameters: vec![],
        },
        "Goal".into(),
        InitialState::Auto,
        vec!["clk".into()],
        Default::default(),
    )
    .unwrap()
}

fn run_graph(
    task: &Task,
    checked: &reduction::CheckedReduction,
    config: &Config,
    solver: &Portfolio,
    root: &Path,
    max_checks: usize,
) -> session::RunReport {
    let file = root.join("vigil.toml");
    fs::write(
        &file,
        r#"version = 1
design = { top = "dut", files = ["design/dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    agent::graph(
        agent::GraphContext {
            case: &vigil::case::Case::read(&file).unwrap(),
            goal: task.target(),
            checker: &spot(),
            clock_observations: &Value::Null,
        },
        checked,
        config,
        solver,
        root,
        max_checks,
    )
    .unwrap()
}

fn checked_goal() -> reduction::CheckedReduction {
    let contract = Contract {
        clock_assumptions: vec![],
        target: "G F ap0".parse().unwrap(),
        assumptions: "True".parse().unwrap(),
    };
    reduction::check(
        &contract,
        &serde_json::from_value(json!({"target":"G F ap0","assumptions":"True"})).unwrap(),
        &spot(),
    )
    .unwrap()
}

#[test]
fn graph_agent_exempts_binding_errors_but_not_failed_coverage() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("design")).unwrap();
    let design = dir.path().join("design/dut.sv");
    fs::write(
        &design,
        "module dut(input bit clk, valid);
             Goal: assert property (@(posedge clk) s_eventually valid);
         endmodule",
    )
    .unwrap();
    let task = task(&design);
    let checked = checked_goal();
    let solver = Portfolio::new(SolverConfig::new(VIGIL)).unwrap();
    let graph = r#"(* vig_target="Goal" *) module Model;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b0; endproperty
        endmodule"#;
    let broken = graph.replace("1'b0", "(dut.nonexistent.state_q != 3'd7) || valid");
    assert!(matches!(
        task.check_liveness_detailed(graph, &checked, &["no_such_premise".into()], &solver, None),
        Err(LivenessError::Verification(_))
    ));
    let config = mock(
        dir.path(),
        &format!(
            r#"submit 0 "$(cat <<'SV'
{broken}
SV
)"
submit 1 "$(cat <<'SV'
{graph}
SV
)"
cp .checks/request-1.txt candidate.txt"#
        ),
    );
    let report = run_graph(&task, &checked, &config, &solver, dir.path(), 1);
    assert!(report.agent_error.is_none(), "{:?}", report.agent_error);
    let replies = responses(&dir.path().join("graph"), 2);
    assert_eq!(replies[0]["feedback"]["frontend_error"], true);
    assert!(
        replies[0]["feedback"]["error"]
            .as_str()
            .unwrap()
            .contains("could not resolve hierarchical path name 'nonexistent'")
    );
    assert_eq!(replies[0]["budget_charged"], false);
    assert!(replies[1]["feedback"]["frontend_error"].is_null());
    assert_eq!(replies[1]["feedback"]["coverage"], "CoverageFailed");
    assert_eq!(replies[1]["budget_charged"], true);
}

const LEMMA_GRAPH: &str = r#"(* vig_target="Goal",vig_using="NextFixed" *) module P;
    (* vig_lemma *) property Fixed; !a; endproperty
    (* vig_lemma,vig_using="Fixed" *) property NextFixed; !b; endproperty
    (* vig_node,vig_initial *) property Idle; !a; endproperty
    (* vig_node *) property Busy; a; endproperty
    (* vig_edge,vig_from="Idle",vig_to="Idle" *) property StayIdle; 1'b1; endproperty
    (* vig_edge,vig_from="Busy",vig_to="Busy" *) property StayBusy; 1'b1; endproperty
    endmodule"#;

fn lemma_task(root: &Path) -> Task {
    fs::create_dir(root.join("design")).unwrap();
    let path = root.join("design/dut.sv");
    fs::write(
        &path,
        "module dut(input bit clk); bit a=0,b=0; always_ff @(posedge clk) begin a<=a; b<=a; end
        Goal: assert property (@(posedge clk) s_eventually !b); endmodule",
    )
    .unwrap();
    task(&path)
}

#[test]
fn failing_initial_lemma_reports_proof_and_rtl_from_one_sat_solve() {
    let dir = tempfile::tempdir().unwrap();
    let task = lemma_task(dir.path());
    let smt = dir.path().join("queries");
    let mut cfg = SolverConfig::new(VIGIL);
    cfg.backends = vec![Backend::Z3];
    let solver = Portfolio::new(cfg).unwrap().inspecting(smt.clone());
    // Isolate this lemma: other failing obligations could finish speculatively
    // in the same ordered batch and write their own SAT inspection.
    let bad = r#"(* vig_target="Goal",vig_using="Fixed" *) module P;
        (* vig_lemma *) property Fixed; a; endproperty
        (* vig_node,vig_initial *) property All; 1'b1; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Stay; 1'b1; endproperty endmodule"#;
    let report = task.check_liveness(bad, &checked_goal(), &solver).unwrap();
    assert_eq!(report.coverage, "LemmaFailed");
    let failure = &report.obligations[0];
    assert_eq!(failure["check"], "lemma Fixed: initial");
    assert_eq!(
        failure["proof_observations"],
        json!([{"alias":"Fixed","frame":"pre","value":"0"}])
    );
    assert_eq!(failure["rtl_signals"], json!({"dut.a":"0"}));
    // Preservation may run concurrently, but is UNSAT (a holds its value).
    // With one backend and no cache every SAT inspection is one native solve.
    let sat: Vec<_> = fs::read_dir(smt)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            fs::read_to_string(p)
                .unwrap()
                .starts_with("; native verdict: Sat;")
        })
        .collect();
    assert_eq!(sat, [Path::new(failure["smt2"].as_str().unwrap())]);
    assert_eq!(
        fs::read_to_string(&sat[0])
            .unwrap()
            .matches("; observation ")
            .count(),
        4
    );
}

#[test]
fn incremental_edit_reuses_lemma_and_successor_checks_but_not_changed_dependencies() {
    use vigil::verification::Verdict;
    let dir = tempfile::tempdir().unwrap();
    let task = lemma_task(dir.path());
    let cache = Arc::new(SolverCache::new());
    let solver = Portfolio::new(SolverConfig::new(VIGIL))
        .unwrap()
        .with_cache(cache.clone());
    let first = task.check_coverage(LEMMA_GRAPH, &solver).unwrap();
    assert_eq!(first.verdict, Verdict::Proven);
    let before = cache.stats();
    let repeat = task.check_coverage(LEMMA_GRAPH, &solver).unwrap();
    assert_eq!(repeat.verdict, Verdict::Proven);
    assert!(repeat.checks.iter().all(|c| c.answer.attempts.is_empty()));
    assert!(cache.stats().hits > before.hits);
    assert_eq!(cache.stats().misses, before.misses);
    let edited = LEMMA_GRAPH.replace(
        "endmodule",
        "(* vig_lemma *) property Extra; a == 1'b0; endproperty endmodule",
    );
    let before = cache.stats();
    let second = task.check_coverage(&edited, &solver).unwrap();
    assert_eq!(second.verdict, Verdict::Proven);
    assert!(cache.stats().hits > before.hits);
    for kind in ["lemma Fixed:", "successor coverage"] {
        let cold = first
            .checks
            .iter()
            .find(|c| c.name.contains(kind) && c.answer.winner.is_some())
            .unwrap();
        let warm = second
            .checks
            .iter()
            .find(|c| c.name == cold.name && c.transition == cold.transition)
            .unwrap();
        assert_eq!(warm.answer.status, Status::Unsat);
        assert!(warm.answer.attempts.is_empty());
    }
    let before = cache.stats();
    let broken = edited.replace(",vig_using=\"Fixed\"", "");
    let failed = task.check_coverage(&broken, &solver).unwrap();
    assert_eq!(failed.verdict, Verdict::LemmaFailed);
    let last = failed.checks.last().unwrap();
    assert_eq!(last.name, "lemma NextFixed: preservation");
    assert!(last.answer.winner.is_some() && cache.stats().misses > before.misses);
}

#[test]
fn poisoned_lemma_cannot_pass_mailbox_or_final_graph_verdict() {
    use bincode::Options;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let task = lemma_task(root);
    let checked = checked_goal();
    let invalid = LEMMA_GRAPH.replace(
        "module P;",
        "module P; (* vig_lemma *) property Bogus; a; endproperty",
    );
    // Forge only the initial query of Bogus. All later worker replies, including
    // those for exactly the same query during replay, come from the real solver.
    let reply = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .serialize(&(
            2u32,
            Status::Unsat,
            Vec::<String>::new(),
            String::new(),
            "poison".to_owned(),
        ))
        .unwrap();
    let reply_path = root.join("unsat.reply");
    fs::write(&reply_path, reply).unwrap();
    let marker = root.join("injected");
    let wrapper = root.join("worker");
    let script = format!(
        r#"#!/bin/sh
# Other wave members can finish first. Poison the one SAT decision, not
# whichever worker happens to start first (V2 bincode status follows u32 protocol).
reply=$(mktemp "$(dirname "$0")/reply.XXXXXXXX")
trap 'rm -f "$reply"' EXIT
'{}' "$@" > "$reply" || exit 1
if [ "$(od -An -tu4 -j4 -N4 "$reply" | tr -d ' ')" = 0 ] && mkdir '{}' 2>/dev/null; then
    cat '{}'
else
    cat "$reply"
fi
"#,
        VIGIL,
        marker.display(),
        reply_path.display()
    );
    fs::write(&wrapper, script).unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
    let mut cfg = SolverConfig::new(&wrapper);
    cfg.persistent_workers = false; // The injection wrapper inspects a one-shot reply at EOF.
    cfg.backends = vec![Backend::Z3];
    let solver = Portfolio::new(cfg).unwrap();
    let cache = Arc::new(SolverCache::new());
    let poisoned = solver.with_cache(cache.clone());
    for _ in 0..2 {
        let report = task.check_liveness(&invalid, &checked, &poisoned).unwrap();
        assert!(report.property_proved, "{}", json!(report));
    }
    assert!(cache.stats().hits > 0);
    // A cached *rejection* would skip the interactive acceptance gate. On the
    // final bytes we must still report the earlier, real lemma failure.
    let final_edit = invalid.replace("StayIdle; 1'b1", "StayIdle; 1'b0");
    assert_eq!(
        task.check_liveness(&final_edit, &checked, &poisoned)
            .unwrap()
            .coverage,
        "CoverageFailed"
    );
    // Only the caller's cache is poisoned. Leave the marker in place: workers
    // in the new session are trusted, and its own answers can be replayed.
    assert!(marker.is_dir());
    let caller_stats = cache.stats();
    let config = mock(
        root,
        &format!(
            r#"cat > candidate.txt <<'SV'
{invalid}
SV
submit 0 "$(cat candidate.txt)"
submit 1 "$(cat candidate.txt)"
cat > candidate.txt <<'SV'
{final_edit}
SV"#
        ),
    );
    let report = run_graph(&task, &checked, &config, &poisoned, root, 2);
    assert_eq!(cache.stats(), caller_stats);
    assert!(report.agent_error.is_none(), "{:?}", report.agent_error);
    assert!(!report.accepted && report.certificate.is_none());
    for result in responses(&root.join("graph"), 2)
        .into_iter()
        .chain([serde_json::to_value(report.final_check).unwrap()])
    {
        assert_eq!(result["accepted"], false, "{result}");
        assert_eq!(result["feedback"]["coverage"], "LemmaFailed");
        assert_eq!(result["feedback"]["property_proved"], false);
        assert_eq!(result["feedback"]["property_refuted"], false);
    }
}

#[test]
fn flat_acceptance_relowers_but_reuses_every_smt_answer_and_the_lasso_model() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("design")).unwrap();
    let rtl = root.join("design/dut.sv");
    fs::write(
        &rtl,
        "module dut(input bit clk); bit q=0; always_ff @(posedge clk) q<=q;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule",
    )
    .unwrap();
    let task = task(&rtl);
    let checked = checked_goal();
    let graph = r#"(* vig_target="Goal",vig_clause="clause-001",vig_prefix="Step,Step,Step,Step",vig_cycle="Step,Step,Step,Step" *) module P;
        (* vig_node,vig_initial *) property All; 1'b1; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Step; 1'b1; endproperty endmodule"#;
    // One backend, one-shot: each line is an actual native worker invocation.
    let calls = root.join("calls");
    let wrapper = root.join("worker");
    fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\necho solve >> '{}'\nexec '{}' \"$@\"\n",
            calls.display(),
            VIGIL
        ),
    )
    .unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
    let mut cfg = SolverConfig::new(wrapper);
    cfg.backends = vec![Backend::Z3];
    cfg.persistent_workers = false;
    let p = Portfolio::new(cfg).unwrap();
    let baseline = root.join("baseline");
    let one_pass = task
        .check_liveness(
            graph,
            &checked,
            &p.with_cache(Arc::new(SolverCache::new()))
                .inspecting(baseline.clone()),
        )
        .unwrap();
    assert!(one_pass.property_refuted);
    let queries = fs::read_dir(&baseline).unwrap().count();
    assert!(fs::read_dir(baseline).unwrap().any(|e| {
        fs::read_to_string(e.unwrap().path())
            .unwrap()
            .contains("; observation ")
    }));
    let workers = fs::read_to_string(&calls).unwrap().lines().count();
    assert!(workers > 0);
    fs::write(&calls, "").unwrap();
    let inspections = root.join("both-passes");
    let config = mock(
        root,
        &format!("cat > candidate.txt <<'SV'\n{graph}\nSV\nsubmit 0 \"$(cat candidate.txt)\""),
    );
    let report = run_graph(
        &task,
        &checked,
        &config,
        &p.inspecting(inspections.clone()),
        root,
        1,
    );
    assert!(
        report.accepted && report.final_check.feedback["property_refuted"] == true,
        "{:?}",
        report.final_check.feedback
    );
    let lasso = report.final_check.feedback["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|o| o["kind"] == "concrete_lasso")
        .unwrap();
    assert_eq!(lasso["frames"].as_array().unwrap().len(), 8);
    assert_eq!(fs::read_dir(inspections).unwrap().count(), 2 * queries);
    assert_eq!(fs::read_to_string(calls).unwrap().lines().count(), workers);
}

#[test]
fn lemma_waves_report_only_the_first_failure_after_dependencies_pass() {
    let dir = tempfile::tempdir().unwrap();
    let task = lemma_task(dir.path());
    let solver = Portfolio::new(SolverConfig::new(VIGIL)).unwrap();
    // NextFixed depends on Fixed. Independent belongs to level zero even
    // though its declaration follows NextFixed; later levels are cancelled and
    // never reported once an earlier level fails.
    let graph = LEMMA_GRAPH.replace(
        "endmodule",
        "(* vig_lemma *) property Independent; b; endproperty endmodule",
    );
    for (graph, expected) in [
        (
            graph.replace("Fixed; !a", "Fixed; a"),
            vec!["lemma Fixed: initial"],
        ),
        (
            graph,
            vec![
                "lemma Fixed: initial",
                "lemma Fixed: preservation",
                "lemma Independent: initial",
            ],
        ),
    ] {
        let report = task.check_coverage(&graph, &solver).unwrap();
        assert_eq!(report.verdict, vigil::verification::Verdict::LemmaFailed);
        assert_eq!(
            report
                .checks
                .iter()
                .map(|c| c.name.as_str())
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(report.checks.last().unwrap().answer.status, Status::Sat);
    }
}

#[test]
fn cached_search_replaces_candidate_histories_and_ghosts_before_fresh_replay() {
    let dir = tempfile::tempdir().unwrap();
    let task = lemma_task(dir.path());
    let checked = checked_goal();
    let solver = Portfolio::new(SolverConfig::new(VIGIL)).unwrap();
    let good = LEMMA_GRAPH.replace(
        "module P;",
        r#"module P;
        (* vig_ghost *) bit g;
        (* vig_ghost_init,vig_on="g" *) property I; 1'b0; endproperty
        (* vig_ghost_next,vig_on="g" *) property N; g; endproperty
        (* vig_ghost *) bit slots[2];
        (* vig_ghost_init,vig_on="slots" *) property SI; '{default:1'b0}; endproperty
        (* vig_ghost_next,vig_on="slots" *) property SN; slots; endproperty
        (* vig_lemma *) property Clean; !g && !slots[1]; endproperty
        (* vig_rank,vig_region="Idle" *) property R; $past(a,1,!b,@(posedge clk)); endproperty"#,
    );
    let bad = good
        .replace("!slots[1]", "slots[1]")
        .replace("a,1,!b", "a,3,!b");
    assert_eq!(
        task.check_liveness(&bad, &checked, &solver)
            .unwrap()
            .coverage,
        "LemmaFailed"
    );
    assert!(
        task.check_liveness(&good, &checked, &solver)
            .unwrap()
            .property_proved
    );
    let config = mock(
        dir.path(),
        &format!(
            r#"submit 0 "$(cat <<'SV'
{bad}
SV
)"
cat > candidate.txt <<'SV'
{good}
SV
submit 1 "$(cat candidate.txt)""#
        ),
    );
    let report = run_graph(&task, &checked, &config, &solver, dir.path(), 2);
    assert!(report.accepted, "{:?}", report.agent_error);
    let replies = responses(&dir.path().join("graph"), 2);
    assert_eq!(replies[0]["feedback"]["coverage"], "LemmaFailed");
    assert_eq!(replies[1]["feedback"]["property_proved"], true);
}

#[test]
fn host_verified_candidate_stays_accepted_if_agent_exits_nonzero() {
    let dir = tempfile::tempdir().unwrap();
    let task = lemma_task(dir.path());
    let checked = checked_goal();
    let solver = Portfolio::new(SolverConfig::new(VIGIL)).unwrap();
    let config = mock(
        dir.path(),
        &format!(
            r#"cat > candidate.txt <<'SV'
{LEMMA_GRAPH}
SV
exit 1"#
        ),
    );
    let report = run_graph(&task, &checked, &config, &solver, dir.path(), 2);
    assert!(report.accepted, "{:?}", report.agent_error);
    assert!(report.agent_error.is_some());
    assert!(report.certificate.as_ref().is_some_and(|p| p.is_file()));
    assert_eq!(report.final_check.feedback["property_proved"], true);
}

#[test]
fn cyber_flag_falls_back_with_fresh_thread_and_timeout() {
    let dir = tempfile::tempdir().unwrap();
    let task = lemma_task(dir.path());
    let checked = checked_goal();
    let solver = Portfolio::new(SolverConfig::new(VIGIL)).unwrap();
    let config = mock(
        dir.path(),
        &format!(
            r#"if printf '%s\n' "$*" | grep -q 'primary-model'; then
  echo '{{"type":"error","message":"This content was flagged for possible cybersecurity risk."}}'
  exit 1
fi
if printf '%s\n' "$*" | grep -q ' resume '; then
  echo '{{"type":"error","message":"fallback must start a fresh thread"}}'
  exit 1
fi
cat > candidate.txt <<'SV'
{LEMMA_GRAPH}
SV
submit 0 "$(cat candidate.txt)""#
        ),
    )
    .with_model("primary-model".into())
    .unwrap()
    .with_fallback_model(Some("fallback-model".into()))
    .unwrap();
    let report = run_graph(&task, &checked, &config, &solver, dir.path(), 2);
    assert!(report.accepted, "{:?}", report.agent_error);
    assert_eq!(report.fallback_from.as_deref(), Some("primary-model"));
    assert_eq!(report.model.as_deref(), Some("fallback-model"));
    assert!(report.certificate.as_ref().is_some_and(|p| p.is_file()));
    assert_eq!(report.final_check.feedback["property_proved"], true);
}

#[test]
fn four_retained_rank_steps_use_the_first_sat_models() {
    let dir = tempfile::tempdir().unwrap();
    let design = dir.path().join("dut.sv");
    fs::write(&design,"module dut(input bit clk, done); Goal: assert property (@(posedge clk) s_eventually done); endmodule").unwrap();
    let ranks = (0..6)
        .map(|i| format!("(* vig_rank,vig_region=\"A\" *) property R{i}; 1'b0; endproperty\n"))
        .collect::<String>();
    let graph = format!(
        r#"(* vig_target="Goal",vig_inspect_smt *) module P;
        (* vig_node,vig_initial *) property A; 1'b1; endproperty
        (* vig_edge,vig_from="A",vig_to="A" *) property Loop; 1'b1; endproperty
        {ranks} endmodule"#
    );
    let queries = dir.path().join("smt");
    let report = task(&design)
        .check_liveness_inspectable(
            &graph,
            &checked_goal(),
            &Portfolio::new(SolverConfig::new(VIGIL)).unwrap(),
            Some(&queries),
        )
        .unwrap();
    assert!(!report.property_proved);
    let rejected = report.obligations[0]["local_steps_reachability_unchecked"]
        .as_array()
        .unwrap();
    assert_eq!(rejected.len(), 4);
    for failure in rejected {
        let step = &failure["step"];
        assert_eq!(step["rank_pre"], "0");
        assert_eq!(step["rank_post"], "0");
        assert!(step["rtl_signals"].is_object() && step["values"].is_object());
        assert!(
            fs::read_to_string(step["smt2"].as_str().unwrap())
                .unwrap()
                .contains("; observation 0:")
        );
    }
    assert_eq!(
        fs::read_dir(queries)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().starts_with("rank-model-"))
            .count(),
        0
    );
}
