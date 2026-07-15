use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use vigil::EdgeKind;
use vigil::ffi::{self, CompileRequest, FrontendResult};
use vigil::multiclock::{two_clock_smoke, two_clock_smoke_from_frontend, write_two_clock_smoke};

fn manifest_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn test_output_root() -> PathBuf {
    manifest_root().join("target/test-output/multiclock")
}

fn path_is(symbol_path: &str, leaf: &str) -> bool {
    symbol_path == leaf || symbol_path.ends_with(&format!(".{leaf}"))
}

fn compile_two_clock_fixture() -> FrontendResult {
    let source = manifest_root().join("tests/fixtures/two_clock_smoke.sv");
    let request = CompileRequest::new(
        vec![source.to_string_lossy().into_owned()],
        vec!["two_clock_smoke".into()],
    );
    ffi::compile(&request).expect("Slang facade")
}

fn procedure_writes(result: &FrontendResult, owner: &str, state: &str) -> bool {
    result.read_write.iter().any(|access| {
        access.owner == owner && access.access == "write" && path_is(&access.symbol_path, state)
    })
}

fn procedure_reads(result: &FrontendResult, owner: &str, state: &str) -> bool {
    result.read_write.iter().any(|access| {
        access.owner == owner && access.access == "read" && path_is(&access.symbol_path, state)
    })
}

#[test]
fn two_clock_domain_attribution_matches_elaborated_event_and_access_facts() {
    let frontend = compile_two_clock_fixture();
    assert!(frontend.ok, "{:#?}", frontend.diagnostics);
    assert!(frontend.complete, "{:#?}", frontend.unsupported);

    let mut owner_by_state = BTreeMap::new();
    for state in ["a_q", "b_q"] {
        let owners = frontend
            .procedures
            .iter()
            .filter(|procedure| procedure_writes(&frontend, &procedure.id, state))
            .collect::<Vec<_>>();
        assert_eq!(owners.len(), 1, "owners of {state}: {owners:#?}");
        owner_by_state.insert(state, owners[0]);
    }
    assert_ne!(owner_by_state["a_q"].id, owner_by_state["b_q"].id);

    for (state, clock, reset) in [("a_q", "clk_a", "rst_an"), ("b_q", "clk_b", "rst_bn")] {
        let procedure = owner_by_state[state];
        assert_eq!(procedure.events.len(), 2, "{procedure:#?}");
        let clock_event = procedure
            .events
            .iter()
            .find(|event| event.edge.to_ascii_lowercase().contains("pos"))
            .expect("clock event");
        assert!(!clock_event.asynchronous);
        assert!(
            clock_event
                .signal_paths
                .iter()
                .any(|signal| path_is(signal, clock))
        );
        let reset_event = procedure
            .events
            .iter()
            .find(|event| event.edge.to_ascii_lowercase().contains("neg"))
            .expect("reset event");
        assert!(reset_event.asynchronous);
        assert!(
            reset_event
                .signal_paths
                .iter()
                .any(|signal| path_is(signal, reset))
        );
    }
    assert!(procedure_reads(&frontend, &owner_by_state["b_q"].id, "a_q"));

    let smoke = two_clock_smoke_from_frontend(&frontend).expect("fixture-derived smoke artifact");
    assert_eq!(smoke.clock_domains.len(), 2);
    assert_eq!(smoke.updates.len(), 2);
    let event_ids: BTreeSet<_> = smoke.events.iter().map(|event| &event.id).collect();
    assert_eq!(event_ids.len(), smoke.events.len());
    assert_eq!(
        smoke
            .events
            .iter()
            .filter(|event| event.asynchronous)
            .count(),
        2
    );

    for (state, domain_id, clock, reset_event) in [
        ("a_q", "domain_a", "clk_a", "event.rst_an.negedge"),
        ("b_q", "domain_b", "clk_b", "event.rst_bn.negedge"),
    ] {
        let domain = smoke
            .clock_domains
            .iter()
            .find(|domain| domain.id == domain_id)
            .expect("clock domain");
        assert_eq!(domain.clock, clock);
        assert_eq!(domain.owned_state, [state]);
        assert_eq!(domain.asynchronous_reset_events, [reset_event]);
        assert!(event_ids.contains(&domain.active_event));
        assert!(domain.non_triggered_semantics.contains("hold"));
        assert!(domain.non_triggered_semantics.contains(state));

        let update = smoke
            .updates
            .iter()
            .find(|update| update.state == state)
            .expect("domain update");
        assert_eq!(update.domain, domain_id);
        assert_eq!(update.trigger, domain.active_event);
        assert!(update.when_not_triggered.contains("hold"));
        assert!(update.asynchronous_reset.contains(reset_event));
        assert!(
            update
                .next_when_triggered
                .contains(&update.reset_level_guard)
        );
        assert!(update.next_when_triggered.contains(&update.normal_guard));
        assert_eq!(update.source_fact_ids.len(), 2);
    }

    let crossing = smoke
        .dependencies
        .iter()
        .find(|edge| {
            edge.from_name == "a_q" && edge.to_name == "b_q" && edge.kind == EdgeKind::CrossDomain
        })
        .expect("A-to-B cross-domain dependency");
    assert!(crossing.conservative);
    assert!(crossing.step_relation.contains("event.clk_b.posedge"));
    assert!(smoke.cross_domain_policy.contains("over-approximate"));
    assert!(smoke.semantic_scope.contains("no CDC metastability model"));
    for (state, input, clock, reset, reset_event) in [
        ("a_q", "in_a", "clk_a", "rst_an", "event.rst_an.negedge"),
        ("b_q", "a_q", "clk_b", "rst_bn", "event.rst_bn.negedge"),
    ] {
        let clock_event = format!("event.{clock}.posedge");
        for event in [clock_event.as_str(), reset_event] {
            for kind in [EdgeKind::Data, EdgeKind::NextStep] {
                assert!(
                    smoke.dependencies.iter().any(|edge| {
                        edge.from_name == input
                            && edge.to_name == state
                            && edge.kind == kind
                            && edge.step_relation == event
                    }),
                    "missing normal {kind:?} edge for {input} -> {state} on {event}"
                );
            }
        }
        assert!(smoke.dependencies.iter().any(|edge| {
            edge.from_name == clock && edge.to_name == state && edge.kind == EdgeKind::Clock
        }));
        for event in [clock_event.as_str(), reset_event] {
            assert!(
                smoke.dependencies.iter().any(|edge| {
                    edge.from_name == reset
                        && edge.to_name == state
                        && edge.kind == EdgeKind::Control
                        && edge.step_relation == event
                }),
                "missing reset branch-control edge on {event}"
            );
            assert!(
                smoke.dependencies.iter().any(|edge| {
                    edge.from_name == reset
                        && edge.to_name == state
                        && edge.kind == EdgeKind::Reset
                        && edge.step_relation == event
                }),
                "missing typed reset edge on {event}"
            );
        }
        for kind in [EdgeKind::Data, EdgeKind::NextStep] {
            assert!(
                smoke.dependencies.iter().any(|edge| {
                    edge.from_name == state
                        && edge.to_name == state
                        && edge.kind == kind
                        && edge.step_relation.contains("non_triggered_domain_hold")
                        && edge.guard.as_deref().is_some_and(|guard| {
                            guard.contains(&clock_event) && guard.contains(reset_event)
                        })
                }),
                "missing non-triggered hold feedback {kind:?} for {state}"
            );
        }
    }
    for event in ["event.clk_b.posedge", "event.rst_bn.negedge"] {
        assert!(
            smoke.dependencies.iter().any(|edge| {
                edge.from_name == "a_q"
                    && edge.to_name == "b_q"
                    && edge.kind == EdgeKind::CrossDomain
                    && edge.step_relation.contains(event)
            }),
            "missing reset/clock cross-domain marker for {event}"
        );
    }
    let emitted_kinds = smoke
        .dependencies
        .iter()
        .map(|edge| edge.kind.clone())
        .collect::<Vec<_>>();
    for kind in [
        EdgeKind::Data,
        EdgeKind::Control,
        EdgeKind::Reset,
        EdgeKind::Clock,
        EdgeKind::NextStep,
        EdgeKind::CrossDomain,
    ] {
        assert!(
            emitted_kinds.contains(&kind),
            "missing dependency kind {kind:?}"
        );
    }

    assert_eq!(smoke.state_variables.len(), 2);
    for variable in &smoke.state_variables {
        assert_eq!(variable.bit_width, 1);
        assert!(variable.four_state);
        assert!(!variable.signed);
        assert!(variable.source_type.contains("logic"));
        assert!(variable.source_default_initial.contains("'x"));
        assert!(variable.abstraction_initial.contains("unconstrained"));
        assert!(
            variable
                .abstraction_initial
                .contains("no reset value is assumed")
        );
        assert!(
            smoke
                .clock_domains
                .iter()
                .any(|domain| domain.id == variable.clock_domain
                    && domain.owned_state.contains(&variable.name))
        );
    }
    assert!(!smoke.reset_occurrence_assumed);
    assert!(
        smoke
            .reset_premise_policy
            .contains("no reset occurrence is assumed")
    );
    assert!(
        smoke
            .reset_premise_policy
            .contains("abstraction-unconstrained")
    );
    assert!(smoke.frontend_complete);
    assert_eq!(smoke.source_fact_ids.len(), 4);
    assert!(
        smoke
            .events
            .iter()
            .all(|event| !event.classification.is_empty() && !event.signal_paths.is_empty())
    );
}

#[test]
fn event_set_relation_holds_nontriggered_domains_and_samples_coincident_clocks_old_state() {
    let smoke = two_clock_smoke();
    assert_eq!(smoke.event_steps.len(), 16);
    let idle = smoke
        .event_steps
        .iter()
        .find(|step| step.id == "step.no-relevant-event")
        .expect("empty event-set step");
    assert_eq!(idle.state_updates["a_q"], "hold(a_q)");
    assert_eq!(idle.state_updates["b_q"], "hold(b_q)");
    assert!(
        smoke
            .state_variables
            .iter()
            .all(|state| state.source_default_initial.contains("'x")
                && state.abstraction_initial.contains("unconstrained"))
    );
    assert!(!smoke.reset_occurrence_assumed);
    let a_only = smoke
        .event_steps
        .iter()
        .find(|step| step.simultaneous_events == ["event.clk_a.posedge"])
        .expect("A clock step");
    assert!(a_only.state_updates["a_q"].contains("rst_an"));
    assert!(a_only.state_updates["a_q"].contains("in_a"));
    assert_eq!(a_only.state_updates["b_q"], "hold(b_q)");

    let both = smoke
        .event_steps
        .iter()
        .find(|step| step.id == "step.coincident-clocks")
        .expect("coincident clocks");
    assert!(both.state_updates["a_q"].contains("in_a"));
    assert!(both.state_updates["b_q"].contains("a_q"));
    assert!(both.sampling_and_commit.contains("pre-step current state"));

    for domain in &smoke.clock_domains {
        let coincident = smoke
            .event_steps
            .iter()
            .find(|step| step.id == format!("step.{}.coincident-reset-clock", domain.id))
            .expect("coincident reset and clock");
        let state = &domain.owned_state[0];
        assert!(coincident.state_updates[state].contains("ite("));
        assert!(coincident.state_updates[state].contains("1'b0"));
    }
}

#[test]
fn fixture_builder_fails_closed_when_event_classification_does_not_correspond() {
    let mut frontend = compile_two_clock_fixture();
    let event = frontend
        .procedures
        .iter_mut()
        .flat_map(|procedure| procedure.events.iter_mut())
        .find(|event| event.classification == "clock")
        .expect("clock event");
    event.classification = "unclassified".into();
    assert!(two_clock_smoke_from_frontend(&frontend).is_err());
}

#[test]
fn two_clock_smoke_serialization_is_deterministic_and_vigil_relative() {
    let output_root = test_output_root();
    assert!(output_root.starts_with(manifest_root()));
    let first = output_root.join("two-clock-a.json");
    let second = output_root.join("two-clock-b.json");
    write_two_clock_smoke(&first).expect("write first smoke artifact");
    write_two_clock_smoke(&second).expect("write second smoke artifact");
    let first_bytes = fs::read(&first).expect("read first smoke artifact");
    let second_bytes = fs::read(&second).expect("read second smoke artifact");
    assert_eq!(first_bytes, second_bytes);
    let parsed: serde_json::Value = serde_json::from_slice(&first_bytes).expect("valid JSON");
    assert_eq!(parsed["schema_version"], 1);
    assert_eq!(parsed["fixture"], "tests/fixtures/two_clock_smoke.sv");
    assert_eq!(parsed["frontend_complete"], true);
    assert_eq!(parsed["event_steps"].as_array().unwrap().len(), 16);
    assert_eq!(parsed["state_variables"].as_array().unwrap().len(), 2);
    assert_eq!(parsed["reset_occurrence_assumed"], false);
    assert!(
        parsed["reset_premise_policy"]
            .as_str()
            .unwrap()
            .contains("no reset occurrence")
    );
}
