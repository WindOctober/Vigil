use std::collections::BTreeMap;
use std::time::Duration;
use vigil::logic::{
    ltl::Ltl,
    reduction::{self, Contract, Proposal},
    spot::Spot,
};
use vigil::solver::{Config, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};

fn solver() -> Portfolio {
    Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap()
}

fn response() -> (Contract, Proposal) {
    let original = Contract {
        clock_assumptions: vec![],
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
fn conjunct_alignment_is_optional_and_cannot_hide_a_failed_conjunct() {
    let original = Contract {
        clock_assumptions: vec![],
        target: "(G F p) & (F G q)".parse().unwrap(),
        assumptions: Ltl::Constant(true),
    };
    let mut proposal = Proposal {
        clock_assumptions: vec![],
        histories: vec![],
        groups: Default::default(),
        target: "(F G q) & (G F p)".into(),
        assumptions: "True".into(),
    };
    reduction::check(&original, &proposal, &spot()).unwrap();
    proposal.target = "(G F p) & (G F q)".into();
    assert!(reduction::check(&original, &proposal, &spot()).is_err());
}

#[test]
fn only_absorbing_good_literals_separate_from_a_simultaneous_recurring_event() {
    let contract = Contract {
        clock_assumptions: vec![],
        target: "G (a -> X b) & G c & G F (p & q)".parse().unwrap(),
        assumptions: Ltl::Constant(true),
    };
    let mut proposal: Proposal = serde_json::from_value(serde_json::json!({
        "histories":[
            {"name":"prev","initial":false,"update":"a"},
            {"name":"bad","initial":false,"update":"bad | !((!prev | b) & c)"}
        ], "target":"G F (!bad & p & q)", "assumptions":"True"
    }))
    .unwrap();
    reduction::check(&contract, &proposal, &spot()).unwrap();
    proposal.target = "G F (!bad & p) & G F q".into();
    assert!(
        reduction::check(&contract, &proposal, &spot())
            .unwrap_err()
            .contains("(Sat)")
    );
    proposal.target = "G F (!bad & p & q)".into();
    proposal.histories[1].initial = true;
    assert!(
        reduction::check(&contract, &proposal, &spot())
            .unwrap_err()
            .contains("(Sat)")
    );
    proposal.histories[1].initial = false;
    proposal.histories[1].update = "!((!prev | b) & c)".into(); // can recover
    assert!(
        reduction::check(&contract, &proposal, &spot())
            .unwrap_err()
            .contains("(Sat)")
    );
}

#[test]
fn local_mismatch_retries_with_context_and_agent_partitions_cannot_drop_it() {
    let contract = Contract {
        clock_assumptions: vec![],
        target: "(G F a) & (F G !a) & (G F b)".parse().unwrap(),
        assumptions: Ltl::Constant(true),
    };
    let candidate =
        serde_json::json!({"target":"(F G !a) & (G F a) & (F G b)", "assumptions":"True"});
    let check = |groups: serde_json::Value| {
        let mut p = candidate.clone();
        p["groups"] = serde_json::json!({"target":groups});
        reduction::check(&contract, &serde_json::from_value(p).unwrap(), &spot())
    };
    // GF b does not imply FG b in isolation; the full antecedent is empty.
    reduction::check(
        &contract,
        &serde_json::from_value(candidate.clone()).unwrap(),
        &spot(),
    )
    .unwrap();
    check(serde_json::json!([{"source":[1,2,3],"reduced":[2,1,3]}])).unwrap();
    for (groups, reason) in [
        (
            serde_json::json!([{"source":[1,2],"reduced":[1,2]}]),
            "cover every",
        ),
        (
            serde_json::json!([{"source":[1,2,3,1],"reduced":[1,2,3]}]),
            "repeated",
        ),
        (
            serde_json::json!([{"source":[0,2,3],"reduced":[1,2,3]}]),
            "outside",
        ),
        (
            serde_json::json!([{"source":[1,2],"reduced":[1,2]},{"source":[3],"reduced":[3]}]),
            "target group 2",
        ),
    ] {
        assert!(check(groups).unwrap_err().contains(reason));
    }
}

#[test]
fn agent_groups_use_submitted_premise_numbers_before_safety_compaction() {
    let (contract, mut proposal) = safety_premises();
    proposal.groups = serde_json::from_value(serde_json::json!({"assumptions":[
        {"source":[2],"reduced":[2]}, {"source":[1],"reduced":[1]}
    ]}))
    .unwrap();
    let checked = reduction::check(&contract, &proposal, &spot()).unwrap();
    assert_eq!(checked.assumptions(), &"F G env_ok_1".parse().unwrap());
    proposal.groups.assumptions.as_mut().unwrap().swap(0, 1);
    proposal.groups.assumptions.as_mut().unwrap()[0].source = vec![2];
    proposal.groups.assumptions.as_mut().unwrap()[1].source = vec![1];
    assert!(
        reduction::check(&contract, &proposal, &spot())
            .unwrap_err()
            .contains("assumptions group 1")
    );
}

fn safety_premises() -> (Contract, Proposal) {
    let contract = Contract {
        clock_assumptions: vec![],
        target: "G F env_ok".parse().unwrap(),
        assumptions: "G (cancel | a) & G b".parse().unwrap(),
    };
    let proposal = serde_json::from_value(serde_json::json!({
        "histories":[
            {"name":"left","initial":true,"update":"left & (cancel | a)"},
            {"name":"bad","initial":false,"update":"!b | bad"}
        ],
        "target":"G F env_ok", "assumptions":"(G F left) & (F G !bad)"
    }))
    .unwrap();
    (contract, proposal)
}

#[test]
fn folded_premise_equals_the_original_good_literals_at_every_boundary() {
    let (original, proposal) = safety_premises();
    let checked = reduction::check(&original, &proposal, &spot()).unwrap();
    let names: Vec<_> = checked.histories().map(|(n, _, _)| n).collect();
    assert_eq!(names, ["env_ok_1"]); // `env_ok` already names an original AP.
    assert_eq!(checked.assumptions(), &"F G env_ok_1".parse().unwrap());
    let mut f = Formula::default();
    let atoms = original
        .atoms()
        .into_iter()
        .map(|n| (n.clone(), f.bool_input(n)))
        .collect();
    let slots = ["env_ok_1", "left", "bad"]
        .map(|n| {
            (
                n.to_owned(),
                (
                    f.bool_input(format!("{n}_pre")),
                    f.bool_input(format!("{n}_post")),
                ),
            )
        })
        .into();
    let sample = f.bool_input("sample".into());
    let ext = checked.extend(&mut f, &atoms, sample, &slots).unwrap();
    let mut matches = |m: &BTreeMap<String, BoolTerm>| {
        let not_bad = f.not(m["bad"].clone());
        let both_good = f.and(m["left"].clone(), not_bad);
        f.eq(m["env_ok_1"].clone(), both_good)
    };
    let pre = matches(&ext.current);
    let post = matches(&ext.next);
    let solver = solver();
    for (constraints, expected) in [
        (vec![ext.initial.clone(), ext.relation.clone()], Status::Sat),
        (vec![ext.initial, f.not(pre.clone())], Status::Unsat),
        (vec![pre, ext.relation, f.not(post)], Status::Unsat),
    ] {
        assert_eq!(
            solver
                .check(&Query::new(&constraints, &[]).unwrap())
                .unwrap()
                .status,
            expected
        );
    }
}

#[test]
fn folding_cannot_drop_cancellation_or_absorb_unrelated_fairness_or_shared_histories() {
    let (original, mut proposal) = safety_premises();
    proposal.histories[0].update = "left & a".into();
    assert!(
        reduction::check(&original, &proposal, &spot())
            .unwrap_err()
            .contains("assumptions: logical equivalence not established (Sat)")
    );

    let (mut original, mut proposal) = safety_premises();
    original.assumptions = "G (cancel | a) & G b & G F e".parse().unwrap();
    proposal.assumptions += " & G F e";
    let checked = reduction::check(&original, &proposal, &spot()).unwrap();
    assert_eq!(
        checked.assumptions(),
        &"F G env_ok_1 & G F e".parse().unwrap()
    );
    assert_eq!(
        checked.histories().map(|(n, _, _)| n).collect::<Vec<_>>(),
        ["env_ok_1"]
    );

    let (mut original, mut proposal) = safety_premises();
    original.target = "G (cancel | a)".parse().unwrap();
    proposal.target = "G F left".into();
    let checked = reduction::check(&original, &proposal, &spot()).unwrap();
    assert_eq!(
        checked.histories().map(|(n, _, _)| n).collect::<Vec<_>>(),
        ["left", "bad"]
    );
}

#[test]
fn future_extension_preserves_initial_values_and_simultaneous_history_updates() {
    // This monitor remembers a violation at time zero forever. Dropping the
    // history initialization or replacing current histories by their updates
    // breaks the equivalence, even though the final target is prefix-insensitive.
    let original = Contract {
        clock_assumptions: vec![],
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
        clock_assumptions: vec![],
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
        let case = vigil::case::Case::read(
            &root.join(format!("benchmark/Liveness/cases/{id}/vigil.toml")),
        )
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
        clock_assumptions: vec![],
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
            clock_assumptions: vec![],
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
fn independent_stages_retry_their_own_threads_against_the_fixed_task() {
    use std::os::unix::fs::PermissionsExt;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("tools")).unwrap();
    let mock = dir.path().join("tools/codex");
    let candidate = std::fs::read_to_string(root.join("examples/reductions/delay.json")).unwrap();
    std::fs::write(
        &mock,
        format!(
            r#"#!/bin/sh
set -eu
prompt=$(cat)
case "$PWD" in
  */run/proof) id=00000000-0000-0000-0000-000000000001 ;;
  */graph/proof) id=00000000-0000-0000-0000-000000000002 ;;
  *) exit 1 ;;
esac
case " $* " in
  *" resume $id "*)
    case "$prompt" in *"Host feedback:"*) ;; *) exit 1 ;; esac
    test -s ../retry-01/feedback.json
    case "$PWD" in
      */run/proof) printf '%s' '{candidate}' > candidate.txt ;;
      */graph/proof) cp '{0}/tests/fixtures/reduced/delay.sva' candidate.txt ;;
    esac ;;
  *" resume "*|*" --ephemeral "*) exit 1 ;;
  *) case "$PWD" in
       */run/proof) printf 'invalid reduction' > candidate.txt ;;
       */graph/proof)
         for file in ../../proof-reference.md ../../proof-witness-reference.md ../../source-bindings.json ../../rtl/source-0.sv ../../rtl/index.json ../../rtl/signals.tsv ../../proof-task.json; do test -s "$file"; done
         sed '/vig_rank/,/endproperty/d' '{0}/tests/fixtures/reduced/delay.sva' > candidate.txt ;;
     esac ;;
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
            "benchmark/Liveness/cases/LIV-000053/vigil.toml",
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
    let graph = std::path::Path::new(saved)
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("graph");
    let evidence: serde_json::Value =
        serde_json::from_slice(&std::fs::read(graph.join("retry-01/feedback.json")).unwrap())
            .unwrap();
    let pointer = evidence["next_check"]["evidence"].as_str().unwrap();
    assert_eq!(
        evidence.pointer(pointer).unwrap()["obligation"],
        "missing_rank_for_scc"
    );
    assert_eq!(std::fs::read_to_string(saved).unwrap(), candidate);
    assert_eq!(
        report["run"]["thread_id"],
        "00000000-0000-0000-0000-000000000001"
    );
    assert_eq!(
        report["graph_run"]["thread_id"],
        "00000000-0000-0000-0000-000000000002"
    );
    assert_eq!(report["property_proved"], true);
}

#[test]
fn partial_compaction_certifies_only_folded_terms_and_keeps_their_observations() {
    let (mut original, mut proposal) = safety_premises();
    original.assumptions = "G (cancel | a) & G b & (F G p | G F q)".parse().unwrap();
    proposal.assumptions += " & (F G p | G F q)";
    for grouped in [false, true] {
        if grouped {
            proposal.groups=serde_json::from_value(serde_json::json!({"assumptions":[{"source":[1],"reduced":[1]},{"source":[2],"reduced":[2]},{"source":[3],"reduced":[3]}]})).unwrap();
        }
        let c = reduction::check(&original, &proposal, &spot()).unwrap();
        assert_eq!(
            c.assumptions(),
            &"F G env_ok_1 & (F G p | G F q)".parse().unwrap()
        );
        let mut f = Formula::default();
        let atoms = original
            .atoms()
            .into_iter()
            .map(|n| (n.clone(), f.bool_input(n)))
            .collect();
        let slots = ["env_ok_1", "bad", "left"]
            .map(|n| {
                (
                    n.into(),
                    (f.bool_input(format!("{n}0")), f.bool_input(format!("{n}1"))),
                )
            })
            .into();
        let sample = f.boolean(true);
        let ext = c.extend(&mut f, &atoms, sample, &slots).unwrap();
        assert!(ext.next.contains_key("bad") && ext.next.contains_key("left"));
    }
    // The selector is a kept Streett term that reads the good literal. It
    // cannot be orphaned even if two other uses would qualify for folding.
    proposal.groups = Default::default();
    proposal.assumptions = proposal.assumptions.replace("F G p", "F G left");
    original.assumptions = "G (cancel | a) & G b & (G (cancel | a) | G F q)"
        .parse()
        .unwrap();
    let c = reduction::check(&original, &proposal, &spot()).unwrap();
    assert_eq!(c.histories().count(), 2);
    assert!(c.histories().any(|(n, _, _)| n == "left"));
}

#[test]
fn clock_entries_are_bijective_and_each_word_has_a_private_alphabet() {
    use serde_json::json;
    let (mut original, _) = response();
    original
        .clock_assumptions
        .push(vigil::logic::ClockAssumption {
            clock: "negedge c".into(),
            assumptions: "G F a".parse().unwrap(),
        });
    let d = json!({"clock":"negedge c", "assumptions":"G F a", "histories":[{"name":"last","initial":false,"update":"a"}]});
    let candidate = json!({"target":"G F (!pending | q)", "assumptions":"True", "histories":[{"name":"pending","initial":false,"update":"(p | pending) & !q"}],"clock_assumptions":[d]});
    let check = |p| reduction::check(&original, &serde_json::from_value(p).unwrap(), &spot());
    check(candidate.clone()).unwrap();
    for (pointer, value, reason) in [
        ("/clock_assumptions", json!([]), "missing clock domain"),
        (
            "/clock_assumptions",
            json!([d, d]),
            "duplicate clock domain",
        ),
        (
            "/clock_assumptions/0/clock",
            json!("posedge c"),
            "unknown clock domain",
        ),
        (
            "/clock_assumptions/0/histories/0/name",
            json!("pending"),
            "duplicate",
        ),
        (
            "/clock_assumptions/0/histories/0/name",
            json!("p"),
            "duplicate",
        ),
        ("/histories/0/name", json!("a"), "duplicate"),
        (
            "/clock_assumptions/0/histories/0/update",
            json!("q"),
            "update must be Boolean",
        ),
        (
            "/clock_assumptions/0/histories/0/update",
            json!("pending"),
            "update must be Boolean",
        ),
        (
            "/clock_assumptions/0/assumptions",
            json!("G F pending"),
            "unknown proposition",
        ),
        (
            "/clock_assumptions/0/assumptions",
            json!("G F q"),
            "unknown proposition",
        ),
        (
            "/histories/0/update",
            json!("last"),
            "update must be Boolean",
        ),
        ("/assumptions", json!("G F a"), "unknown proposition"),
        ("/target", json!("G F last"), "unknown proposition"),
        (
            "/clock_assumptions/0/assumptions",
            json!("F G a"),
            "equivalence not established",
        ),
    ] {
        let mut p = candidate.clone();
        *p.pointer_mut(pointer).unwrap() = value;
        let e = check(p).unwrap_err();
        assert!(e.contains(reason), "{pointer}: {e}");
    }
    original.clock_assumptions.clear();
    assert!(
        reduction::check(
            &original,
            &serde_json::from_value(candidate).unwrap(),
            &spot()
        )
        .unwrap_err()
        .contains("unknown clock domain")
    );
}

#[test]
fn grouped_per_clock_compaction_allocates_in_host_order_across_all_domains() {
    use serde_json::json;
    use vigil::logic::ClockAssumption;
    let original = Contract {
        target: "G F t".parse().unwrap(),
        assumptions: "G a & G b".parse().unwrap(),
        clock_assumptions: vec![
            ClockAssumption {
                clock: "negedge clk".into(),
                assumptions: "G c & G d".parse().unwrap(),
            },
            ClockAssumption {
                clock: "posedge other".into(),
                assumptions: "G F e".parse().unwrap(),
            },
        ],
    };
    let history = |name, ap| json!({"name":name,"initial":true,"update":format!("{name} & {ap}")});
    let mut proposal = json!({"target":"G F t","histories":[history("ha","a"),history("hb","b")],"assumptions":"G F ha & F G hb",
        "clock_assumptions":[{"clock":"posedge other","assumptions":"G F e","histories":[history("env_ok","e")]},
        {"clock":"negedge clk","assumptions":"G F hc & F G hd","histories":[history("hc","c"),history("hd","d")],
        "groups":[{"source":[1],"reduced":[1]},{"source":[2],"reduced":[2]}]}]});
    let check = |p| reduction::check(&original, &serde_json::from_value(p).unwrap(), &spot());
    let checked = check(proposal.clone()).unwrap();
    assert_eq!(checked.histories().next().unwrap().0, "env_ok_1");
    let d = &checked.clock_assumptions()[0];
    assert_eq!(d.clock(), "negedge clk");
    assert_eq!(d.histories().next().unwrap().0, "env_ok_2");
    assert_eq!(checked.clock_assumptions()[1].clock(), "posedge other");
    proposal["clock_assumptions"][1]["groups"][1]["source"] = json!([1]);
    assert!(check(proposal).unwrap_err().contains("repeated conjunct"));
}
