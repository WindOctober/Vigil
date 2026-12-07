mod common;

use std::path::Path;
use vigil::case::Case;
use vigil::initialization::InitialState;
use vigil::solver::{Config, Portfolio};

fn case() -> Case {
    Case::read(Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/cases/LIV-000422/vigil.toml"
    )))
    .unwrap()
}

#[test]
fn configured_reset_computes_the_initial_state_from_rtl_on_every_backend() {
    use vigil::solver::{Backend, Query, Status};
    use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
    use vigil::vir::SignalStorage;

    let case = case();
    for seed in [1, 2] {
        let mut source = common::rtl("");
        if seed == 2 {
            source.replacements.push((
                "lfsr_q <= DefaultSeedLocal;".into(),
                "lfsr_q <= LfsrDw'(2);".into(),
            ));
        }
        let loaded = common::lower(
            &case.request,
            common::lfsr_model(),
            "model.sva",
            Some(&source),
        )
        .unwrap();
        let design = &loaded.design.design;
        let q = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_q")
            .unwrap();
        assert!(matches!(
            q.storage,
            SignalStorage::Variable {
                initializer: None,
                ..
            }
        ));
        let InitialState::AfterReset {
            signal,
            active_level,
        } = case.initialization.resolve(design).unwrap()
        else {
            panic!("missing configured reset")
        };
        let mut system =
            TransitionSystem::with_expressions(design, &loaded.graph.state_expressions()).unwrap();
        let options = InitialOptions {
            after_reset: Some(signal),
            reset_active_level: Some(active_level),
            assumptions: loaded
                .graph
                .contract()
                .assumptions
                .iter()
                .map(|c| c.expression)
                .collect(),
            ..Default::default()
        };
        let initial = system.initial_state(design, &options).unwrap();
        let state = system
            .updates
            .iter()
            .find(|u| u.signal == q.id)
            .unwrap()
            .before
            .clone();
        let reset = system
            .inputs
            .iter()
            .find(|i| i.signal == signal)
            .unwrap()
            .before
            .clone();
        let expected = system.formula.logic_known(8, seed, false);
        let released = system.formula.logic_known(1, 1, false);
        let seed_matches = system.formula.same_value(state, expected);
        let reset_matches = system.formula.same_value(reset, released);
        let both = system.formula.and(seed_matches, reset_matches);
        let wrong = system.formula.not(both);
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let solver = Portfolio::new(config).unwrap();
            assert_eq!(
                solver
                    .check(&Query::new(std::slice::from_ref(&initial.predicate), &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Sat,
                "{backend:?}"
            );
            assert_eq!(
                solver
                    .check(&Query::new(&[initial.predicate.clone(), wrong.clone()], &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Unsat,
                "{backend:?}, seed={seed}"
            );
        }
        assert!(
            system
                .initial_state(
                    design,
                    &InitialOptions {
                        reset_active_level: Some(!active_level),
                        ..options.clone()
                    }
                )
                .is_err()
        );
        let data = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_en_i")
            .unwrap()
            .id;
        assert!(
            system
                .initial_state(
                    design,
                    &InitialOptions {
                        after_reset: Some(data),
                        ..options
                    }
                )
                .is_err()
        );
    }
}

const SETUP: &str = r#"version = 1
design = {top="dut",files=["dut.sv"],input_domain="four_state"}
verify = {targets=["Goal"]}
[[clock]]
signal = "clk"
initial_phase = 0
"#;
const PULSE: &str = r#"[initialization]
kind = "reset"
signal = "clear"
active_level = 1
"#;
const SEQUENCE: &str = r#"[[reset]]
signal = "clear"
active_level = 1
[initialization]
kind = "sequence"
steps = [{assume="!clk && clear"}, {assume="clk && clear"}, {assume="!clk && clear"}, {assume="!clk && !clear"}]
"#;
const DUT: &str = r#"module dut(input bit clk, input logic clear, rst_unbound, input logic [1:0] wide);
    bit q = 1, monitor = 1;
    always_ff @(posedge clk or posedge clear) if (clear) q <= 0; else q <= 1;
    always_ff @(posedge clk) if (clear) monitor <= 0; else monitor <= 1;
    Goal: assert property (@(posedge clk) s_eventually (q == monitor || clear));
endmodule"#;

fn fixture(config: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("vigil.toml"), format!("{SETUP}{config}")).unwrap();
    std::fs::write(dir.path().join("dut.sv"), DUT).unwrap();
    dir
}

#[test]
fn startup_reset_is_auto_declared_and_both_running_rails_are_constrained_only_when_locked() {
    use vigil::solver::{Query, Status};
    use vigil::symbolic::transition::{ResetMode, TransitionSystem};
    let dir = fixture(PULSE);
    let mut case = Case::read(&dir.path().join("vigil.toml")).unwrap();
    assert_eq!(case.reset_mode, ResetMode::Locked);
    assert_eq!(case.resets.len(), 1);
    let design = vigil::frontend::lower(&case.request).unwrap().design;
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for mode in [ResetMode::Locked, ResetMode::Dynamic] {
        case.reset_mode = mode;
        let mut s =
            TransitionSystem::with_clocks(&design, &[], case.transition_options(), &case.clocks)
                .unwrap();
        let (_, schedule) = s.clock_constraints();
        let query = |condition| {
            solver
                .check(
                    &Query::new(&[s.relation.clone(), schedule.clone(), condition], &[]).unwrap(),
                )
                .unwrap()
                .status
        };
        let released = s.formula.logic_known(1, 0, false);
        for name in ["clear", "rst_unbound"] {
            let input = s
                .inputs
                .iter()
                .find(|i| design.signal(i.signal).name == name)
                .unwrap();
            for boundary in [&input.before, &input.sampled] {
                let same = s.formula.same_value(boundary.clone(), released.clone());
                assert_eq!(
                    query(s.formula.not(same)),
                    if name == "clear" && mode == ResetMode::Locked {
                        Status::Unsat
                    } else {
                        Status::Sat
                    }
                );
            }
        }
        let input = s
            .inputs
            .iter()
            .find(|i| design.signal(i.signal).name == "clear")
            .unwrap();
        let before = s.formula.same_value(input.before.clone(), released);
        let asserted = s.formula.logic_known(1, 1, false);
        let after = s.formula.same_value(input.sampled.clone(), asserted);
        assert_eq!(
            query(s.formula.and(before, after)),
            if mode == ResetMode::Dynamic {
                Status::Sat
            } else {
                Status::Unsat
            }
        );
    }
}

#[test]
fn reset_declarations_are_validated_even_in_dynamic_mode() {
    let decl = |name, level| format!("[[reset]]\nsignal = '{name}'\nactive_level = {level}\n");
    let explicit = decl("clear", 1);
    let dir = fixture(&format!("{explicit}{PULSE}"));
    let path = dir.path().join("vigil.toml");
    assert_eq!(Case::read(&path).unwrap().resets.len(), 1);
    for (config, msg) in [
        (decl("clear", 2), "active_level"),
        (decl("", 0), "nonempty"),
        (decl("clk", 0), "clock"),
        (format!("{explicit}{explicit}"), "duplicate"),
        (format!("{}{PULSE}", decl("clear", 0)), "conflicting"),
        (
            format!("[[clock]]\nsignal = 'second'\nrate_inputs = ['clear']\n{explicit}"),
            "rate_input",
        ),
    ] {
        std::fs::write(&path, format!("{SETUP}{config}")).unwrap();
        let err = Case::read(&path).err().unwrap();
        assert!(err.contains(msg), "{config}: {err}");
    }
    for name in ["missing", "wide", "q"] {
        std::fs::write(
            &path,
            format!("reset_mode = 'dynamic'\n{SETUP}{}", decl(name, 0)),
        )
        .unwrap();
        let case = Case::read(&path).unwrap();
        assert!(
            case.task("Goal".into())
                .err()
                .unwrap()
                .contains("scalar top-level input")
        );
    }
}

#[test]
fn subcycle_clear_refutes_the_synchronous_monitor_only_under_dynamic_override() {
    // Use binary inputs here: the counterexample must be a real reset pulse, not X/Z.
    let dir = fixture(SEQUENCE);
    let path = dir.path().join("vigil.toml");
    let config = format!("{SETUP}{SEQUENCE}").replace("four_state", "two_state");
    std::fs::write(&path, &config).unwrap();
    let reduction = dir.path().join("reduction.json");
    std::fs::write(&reduction, r#"{"target":"G F ap0","assumptions":"True"}"#).unwrap();
    let proof = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property OK; q == monitor; endproperty
        (* vig_edge,vig_from="OK",vig_to="OK" *) property Step; 1'b1; endproperty endmodule"#;
    let witness = proof.replace("q == monitor", "1'b1").replace("vig_target=", r#"vig_clause="clause-001",vig_prefix="Step,Step,Step,Step",vig_cycle="Step,Step,Step,Step",vig_target="#);
    let run = |source, mode: Option<&str>| {
        let graph = dir.path().join("certificate.sva");
        std::fs::write(&graph, source).unwrap();
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_vigil"));
        if let Some(mode) = mode {
            cmd.args(["--reset-mode", mode]);
        }
        cmd.arg("--case")
            .arg(&path)
            .arg("--check-reduction")
            .arg(&reduction)
            .arg("--check-proof")
            .arg(graph)
            .output()
            .unwrap()
    };
    let report = |out: std::process::Output| {
        serde_json::from_slice::<serde_json::Value>(&out.stdout)
            .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stderr)))
    };
    assert_eq!(report(run(proof, None))["property_proved"], true);
    let counterexample = report(run(&witness, Some("dynamic")));
    assert_eq!(counterexample["property_refuted"], true);
    let frames = counterexample["rtl"]["obligations"][0]["frames"]
        .as_array()
        .unwrap();
    assert!(frames.iter().any(|f| f["sample"] == true
        && f["signals"]["dut.clear"] == "0"
        && f["signals"]["dut.monitor"] == "1"
        && f["signals"]["dut.q"] == "0"));
    std::fs::write(&path, config.replace("!clk && !clear", "!clk && clear")).unwrap();
    let failed = run(proof, None);
    assert!(!failed.status.success());
    assert!(
        String::from_utf8_lossy(&failed.stderr)
            .contains("inconsistent initial domain with locked resets")
    );
}
