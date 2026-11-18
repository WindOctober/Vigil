use std::collections::BTreeMap;
use std::time::Duration;
use vigil::logic::{
    reduction::{self, Contract, Proposal},
    spot::Spot,
};
use vigil::solver::{Config, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;

fn solver() -> Portfolio {
    Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap()
}

fn response() -> (Contract, Proposal) {
    let original = Contract {
        target: "G (p -> F q)".parse().unwrap(),
        assumptions: "True".parse().unwrap(),
    };
    let proposal = serde_json::from_str(
        r#"{
        "histories":[{"name":"pending","initial":false,"update":"(p | pending) & !q"}],
        "target":"G F (!pending | q)", "assumptions":"True"
    }"#,
    )
    .unwrap();
    (original, proposal)
}

fn spot() -> Spot {
    Spot {
        executable: std::env::var_os("VIGIL_SPOT_BIN")
            .expect("set VIGIL_SPOT_BIN to the tested ltlfilt installation")
            .into(),
        timeout: Duration::from_secs(30),
    }
}

#[test]
fn future_extension_preserves_response_and_rejects_invalid_certificates() {
    let (original, mut proposal) = response();
    let spot = spot();
    let check = |p: &Proposal| reduction::check(&original, p, &spot);
    check(&proposal).unwrap();
    proposal.histories[0].initial = true;
    assert!(
        check(&proposal)
            .unwrap_err()
            .contains("target: logical equivalence not established (Sat)")
    );
    proposal.histories[0].initial = false;
    proposal.histories[0].update = "False".into();
    assert!(
        check(&proposal)
            .unwrap_err()
            .contains("target: logical equivalence not established (Sat)")
    );
    proposal.histories[0].update = "(p | pending) & !q".into();
    proposal.target = "(G F p) -> (G F q)".into();
    assert!(
        check(&proposal)
            .unwrap_err()
            .contains("target: logical equivalence not established (Sat)")
    );
    proposal.target = "G F (!pending | q)".into();
    proposal.assumptions = "G F q".into();
    assert!(
        check(&proposal)
            .unwrap_err()
            .contains("assumptions: logical equivalence not established (Sat)")
    );
}

#[test]
fn future_extension_preserves_initial_values_and_simultaneous_history_updates() {
    // This monitor remembers a violation at time zero forever. Dropping the
    // history initialization or replacing current histories by their updates
    // breaks the equivalence, even though the final target is prefix-insensitive.
    let original = Contract {
        target: "X p".parse().unwrap(),
        assumptions: "True".parse().unwrap(),
    };
    let proposal: Proposal = serde_json::from_str(
        r#"{
      "histories":[
        {"name":"first","initial":true,"update":"False"},
        {"name":"second","initial":false,"update":"first"},
        {"name":"seen","initial":false,"update":"seen | (second & p)"}
      ],
      "target":"F G seen", "assumptions":"True"
    }"#,
    )
    .unwrap();
    reduction::check(&original, &proposal, &spot()).unwrap();
}

#[test]
fn spot_decides_infinite_word_queries_and_rejects_past_syntax() {
    let spot = spot();
    for (formula, expected) in [
        ("True", Status::Sat),
        ("False", Status::Unsat),
        ("G F p & F G !p", Status::Unsat),
        ("F p & !G F p", Status::Sat),
        ("G p & !((p U q) | G p)", Status::Unsat),
        ("G !p & (q U (p & q))", Status::Unsat),
    ] {
        assert_eq!(
            spot.check(&formula.parse().unwrap()).unwrap(),
            expected,
            "{formula}"
        );
    }
    assert!(
        spot.check(&"Y p".parse().unwrap())
            .unwrap_err()
            .contains("future-only")
    );
    let timeout = Spot {
        executable: spot.executable.clone(),
        timeout: Duration::from_nanos(1),
    };
    assert_ne!(
        timeout.check(&"G F p".parse().unwrap()).unwrap(),
        Status::Unsat
    );
    let failure = Spot {
        executable: "/bin/false".into(),
        timeout: spot.timeout,
    };
    assert!(failure.check(&"False".parse().unwrap()).is_err());
}

#[test]
fn future_extension_checks_ordered_trigger_and_strict_response_boundary() {
    let mut original = Contract {
        target: "G ((a & X a & X X b) -> X X X F q)".parse().unwrap(),
        assumptions: "True".parse().unwrap(),
    };
    let proposal: Proposal = serde_json::from_str(
        r#"{
      "histories":[
        {"name":"prev_a","initial":false,"update":"a"},
        {"name":"prev_aa","initial":false,"update":"a & prev_a"},
        {"name":"pending","initial":false,"update":"(b & prev_aa) | (!q & pending)"}
      ],
      "target":"G F (!pending | q)", "assumptions":"True"
    }"#,
    )
    .unwrap();
    let spot = spot();
    reduction::check(&original, &proposal, &spot).unwrap();
    // Permitting a response on the last trigger sample is a different contract.
    original.target = "G ((a & X a & X X b) -> X X F q)".parse().unwrap();
    assert!(
        reduction::check(&original, &proposal, &spot)
            .unwrap_err()
            .contains("logical equivalence not established (Sat)")
    );
}

#[test]
fn history_definitions_cannot_read_unbound_or_temporal_values() {
    let (original, mut proposal) = response();
    for update in ["unknown_bit", "X q", "Y p"] {
        proposal.histories[0].update = update.into();
        assert!(
            reduction::check(&original, &proposal, &spot())
                .unwrap_err()
                .contains("update must be Boolean")
        );
    }
}

#[test]
fn checked_monitor_updates_on_samples_and_holds_between_them() {
    let (original, proposal) = response();
    let solver = solver();
    let checked = reduction::check(&original, &proposal, &spot()).unwrap();
    let mut f = Formula::default();
    let p = f.bool_input("request".into());
    let q = f.bool_input("response".into());
    let sample = f.bool_input("sample".into());
    let before = f.bool_input("history_current".into());
    let after = f.bool_input("history_next".into());
    let atoms = BTreeMap::from([("p".into(), p.clone()), ("q".into(), q.clone())]);
    let slots = BTreeMap::from([("pending".into(), (before.clone(), after.clone()))]);
    let extension = checked
        .extend(&mut f, &atoms, sample.clone(), &slots)
        .unwrap();
    for sampled in [false, true] {
        for (request, response, pending) in (0..8).map(|n| (n & 1 != 0, n & 2 != 0, n & 4 != 0)) {
            let mut constraints = vec![extension.relation.clone()];
            for (term, value) in [
                (&sample, sampled),
                (&p, request),
                (&q, response),
                (&before, pending),
            ] {
                constraints.push(if value {
                    term.clone()
                } else {
                    f.not(term.clone())
                });
            }
            let expected = if sampled {
                (request || pending) && !response
            } else {
                pending
            };
            let query = Query::new(&constraints, &[after.clone().into()]).unwrap();
            let answer = solver.check(&query).unwrap();
            assert_eq!(
                answer.status,
                Status::Sat,
                "extension must not restrict RTL inputs"
            );
            assert_eq!(
                answer.model,
                vec![vigil::solver::ModelValue::Bool(expected)]
            );
            constraints.push(if expected {
                f.not(after.clone())
            } else {
                after.clone()
            });
            assert_eq!(
                solver
                    .check(&Query::new(&constraints, &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Unsat
            );
        }
    }
    assert_eq!(
        solver
            .check(&Query::new(&[extension.initial, before], &[]).unwrap())
            .unwrap()
            .status,
        Status::Unsat
    );
}

#[test]
fn benchmark_reductions_are_checked_against_unchanged_source_properties() {
    use vigil::logic::source::SourceContract;
    let spot = spot();
    for (id, fixture) in [("LIV-000053", "delay"), ("LIV-000072", "gray")] {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let case =
            vigil::case::Case::read(&root.join(format!("benchmark/Liveness/cases/{id}/case.json")))
                .unwrap();
        let design = vigil::frontend::lower(&case.request).unwrap().design;
        let property = design
            .properties()
            .iter()
            .find(|p| p.name == "liveness_a")
            .unwrap();
        let source = SourceContract::read(&design, property.id).unwrap();
        let proposal = serde_json::from_str(
            &std::fs::read_to_string(root.join(format!("examples/reductions/{fixture}.json")))
                .unwrap(),
        )
        .unwrap();
        let checked = reduction::check(&source.contract, &proposal, &spot).unwrap();
        assert!(!checked.target_plan().is_empty());
    }
}

#[test]
fn original_past_formula_requires_explicit_history_lowering() {
    let original = Contract {
        target: "F (Y True)".parse().unwrap(),
        assumptions: "True".parse().unwrap(),
    };
    let proposal: Proposal =
        serde_json::from_str(r#"{"histories":[],"target":"False","assumptions":"True"}"#).unwrap();
    assert!(
        reduction::check(&original, &proposal, &spot())
            .unwrap_err()
            .contains("future-only")
    );
}

#[test]
fn pure_eventuality_and_safety_use_checked_history_not_specialized_dispatch() {
    for (target, update, reduced) in [
        ("F p", "p | seen", "F G (p | seen)"),
        ("G p", "!p | seen", "G F (p & !seen)"),
    ] {
        let original = Contract {
            target: target.parse().unwrap(),
            assumptions: "True".parse().unwrap(),
        };
        let proposal: Proposal = serde_json::from_value(serde_json::json!({
            "histories":[{"name":"seen","initial":false,"update":update}],
            "target":reduced,"assumptions":"True"
        }))
        .unwrap();
        reduction::check(&original, &proposal, &spot()).unwrap();
    }
}

#[test]
fn same_session_handoff_rechecks_both_candidates_against_the_fixed_task() {
    use std::os::unix::fs::PermissionsExt;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = tempfile::tempdir().unwrap();
    let mock = dir.path().join("codex");
    let candidate = std::fs::read_to_string(root.join("examples/reductions/delay.json")).unwrap();
    std::fs::write(
        &mock,
        format!(
            r#"#!/bin/sh
set -eu
prompt=$(cat)
id=00000000-0000-0000-0000-000000000001
case " $* " in
  *" resume $id "*)
    case "$PWD:$prompt" in
      */run/proof:*"Host feedback:"*) printf '%s' '{candidate}' > candidate.txt ;;
      */graph/proof:*"Host feedback:"*) cp '{}/tests/fixtures/reduced/delay.sva' candidate.txt ;;
      */graph/proof:*) printf 'invalid graph' > candidate.txt ;;
      *) exit 1 ;;
    esac ;;
  *" resume "*) exit 1 ;;
  *) printf 'invalid reduction' > candidate.txt ;;
esac
printf '{{"type":"thread.started","thread_id":"%s"}}\n' "$id"
"#,
            root.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&mock, std::fs::Permissions::from_mode(0o700)).unwrap();
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_vigil"))
        .args([
            "--case",
            "benchmark/Liveness/cases/LIV-000053/case.json",
            "--prove",
            "--output-dir",
        ])
        .arg(dir.path().join("runs"))
        .env("VIGIL_CODEX_BIN", mock)
        .current_dir(root)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(report["run"]["accepted"], true);
    assert_eq!(
        report["run"]["final_check"]["feedback"]["property_proved"],
        false
    );
    let saved = report["run"]["certificate"].as_str().unwrap();
    assert_eq!(std::fs::read_to_string(saved).unwrap(), candidate);
    assert_eq!(report["run"]["thread_id"], report["graph_run"]["thread_id"]);
    assert_eq!(report["property_proved"], true);
}
