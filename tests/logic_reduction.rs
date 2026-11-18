use std::time::Duration;
use vigil::logic::{
    reduction::{self, Contract, Proposal},
    spot::Spot,
};
use vigil::solver::Status;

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
