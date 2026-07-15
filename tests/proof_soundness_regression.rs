use std::collections::BTreeMap;
use std::sync::OnceLock;

use vigil::automaton::{bind_automaton_to_ir, build_canonical_automaton};
use vigil::proof::{
    CLOCK_PROGRESS_FORMULA, CLOCK_PROGRESS_ID, bound_predicate_smt, canonical_smt_prelude_text,
    prove_implication, prove_predicate_automaton, run_smt2,
};
use vigil::{AnalysisArtifact, BoundPredicate, EdgeTiming, PredicateAtom, SampleRef};

fn contains_atom(predicate: &BoundPredicate, target: &PredicateAtom) -> bool {
    match predicate {
        BoundPredicate::Atom { atom } => atom == target,
        BoundPredicate::Not { arg } => contains_atom(arg, target),
        BoundPredicate::And { args } | BoundPredicate::Or { args } => {
            args.iter().any(|arg| contains_atom(arg, target))
        }
        BoundPredicate::Const { .. } => false,
    }
}

fn canonical_analysis() -> AnalysisArtifact {
    static ANALYSIS: OnceLock<AnalysisArtifact> = OnceLock::new();
    ANALYSIS
        .get_or_init(|| vigil::analyze_liv_000401().expect("fresh canonical analysis"))
        .clone()
}

#[test]
fn disable_event_is_unsampled_and_distinct_from_sampled_reset_at_trigger() {
    let automaton = build_canonical_automaton().expect("canonical certificate");
    let abort = automaton
        .edges
        .iter()
        .find(|edge| edge.id == "trigger.abort")
        .expect("trigger abort");
    assert_eq!(
        bound_predicate_smt(&abort.bound_guard, SampleRef::Here).unwrap(),
        "current_disable"
    );
    for edge_id in ["trigger.goal0", "trigger.wait", "dormant.idle"] {
        let edge = automaton
            .edges
            .iter()
            .find(|edge| edge.id == edge_id)
            .unwrap();
        let guard = bound_predicate_smt(&edge.bound_guard, SampleRef::Here).unwrap();
        assert!(
            guard.contains("(not current_disable)"),
            "{edge_id}: {guard}"
        );
        assert!(!guard.contains("reset_n"), "{edge_id}: {guard}");
    }
    let waiting = automaton
        .states
        .iter()
        .find(|state| state.id == "waiting")
        .unwrap();
    let waiting_smt = bound_predicate_smt(&waiting.bound_predicate, SampleRef::Here).unwrap();
    assert!(!waiting_smt.contains("reset_n"), "{waiting_smt}");

    let prelude = canonical_smt_prelude_text();
    for witness in [
        "(and reset_n reset_n_next (not reset_n_observed) disable_event)",
        "(and (not reset_n) reset_n_next reset_n_observed (not async_reset_event) (not disable_event))",
    ] {
        let script = format!("(set-logic ALL)\n{prelude}\n(assert {witness})\n(check-sat)\n");
        assert_eq!(run_smt2(&script).unwrap().status, "sat", "{witness}");
    }
    let recovered_pulse =
        "(and async_reset_event reset_n_observed disable_event (not current_disable))";
    let script = format!("(set-logic ALL)\n{prelude}\n(assert {recovered_pulse})\n(check-sat)\n");
    assert_eq!(run_smt2(&script).unwrap().status, "sat");
    let wait_abort = automaton
        .edges
        .iter()
        .find(|edge| edge.id == "wait_abort")
        .expect("waiting abort");
    assert_eq!(
        bound_predicate_smt(&wait_abort.bound_guard, SampleRef::Here).unwrap(),
        "disable_event",
        "an interval pulse must still cancel an already-outstanding attempt"
    );
}

#[test]
fn fixed_phase_schema_rejects_edges_that_forget_an_outstanding_attempt() {
    for edge_id in ["trigger.wait", "wait_progress"] {
        let mut automaton = build_canonical_automaton().expect("canonical certificate");
        let edge = automaton
            .edges
            .iter_mut()
            .find(|edge| edge.id == edge_id)
            .expect("semantic edge");
        edge.to = "dormant".into();
        let error = prove_predicate_automaton(
            &automaton.initial,
            &automaton.goal,
            &automaton.states,
            &automaton.edges,
            &automaton.ranking,
            &automaton.fairness,
            "endpoint-mutation-regression",
        )
        .expect_err("phase endpoint mutation must fail closed");
        assert!(
            error.contains("fixed liveness phase transition schema"),
            "{error}"
        );
    }
}

#[test]
fn dormant_phase_must_be_universal_at_every_trigger_ingress() {
    for (label, predicate) in [
        (
            "sampled_reset",
            BoundPredicate::Atom {
                atom: PredicateAtom::ResetN {
                    at: SampleRef::Here,
                },
            },
        ),
        (
            "sampled_ready",
            BoundPredicate::Atom {
                atom: PredicateAtom::Ready {
                    at: SampleRef::Here,
                },
            },
        ),
        ("false", BoundPredicate::Const { value: false }),
    ] {
        let mut automaton = build_canonical_automaton().expect("canonical certificate");
        automaton
            .states
            .iter_mut()
            .find(|state| state.id == "dormant")
            .expect("dormant phase")
            .bound_predicate = predicate;
        let report = prove_predicate_automaton(
            &automaton.initial,
            &automaton.goal,
            &automaton.states,
            &automaton.edges,
            &automaton.ranking,
            &automaton.fairness,
            &format!("dormant-{label}-mutation"),
        )
        .expect("restrictive predicate must produce a rejected proof report");
        assert_eq!(report.status, "rejected", "{label}: {report:#?}");
        let obligation = report
            .obligations
            .iter()
            .find(|obligation| obligation.id == "state.dormant.exact_trigger_phase")
            .expect("authoritative dormant-phase obligation");
        assert_eq!(obligation.status, "failed", "{label}: {obligation:#?}");
        assert_eq!(obligation.binding.automaton_elements, ["state:dormant"]);
        assert_eq!(
            obligation.binding.property_elements,
            ["NoStarvation_A.trigger_phase"]
        );
        assert!(
            !obligation.counterexample.is_empty(),
            "{label}: restrictive ingress must retain a concrete counterexample"
        );
    }

    let canonical = build_canonical_automaton().expect("canonical certificate");
    let obligation = canonical
        .proof
        .obligations
        .iter()
        .find(|obligation| obligation.id == "state.dormant.exact_trigger_phase")
        .expect("canonical dormant-phase obligation");
    assert_eq!(obligation.status, "proved", "{obligation:#?}");
    assert!(obligation.counterexample.is_empty());
}

#[test]
fn clock_progress_is_exactly_bound_as_a_temporal_path_premise() {
    let analysis = canonical_analysis();
    let unbound = build_canonical_automaton().expect("canonical certificate");
    let mut bound = unbound.clone();
    bind_automaton_to_ir(
        &mut bound,
        &analysis.frontend,
        &analysis.transition_system,
        &analysis.verification_context,
        &analysis.target_property,
    )
    .expect("exact clock-progress context binding");
    let obligations = bound
        .proof
        .obligations
        .iter()
        .map(|obligation| (obligation.id.as_str(), obligation))
        .collect::<BTreeMap<_, _>>();
    let premise = obligations["clock.progress.path_premise.binding"];
    assert_eq!(premise.kind, "temporal_path_premise_binding");
    assert!(premise.formula.contains(CLOCK_PROGRESS_FORMULA));
    assert!(
        premise
            .binding
            .assumptions
            .contains(&CLOCK_PROGRESS_ID.into())
    );
    for id in ["liveness.sampled_steps.bound_8"] {
        assert!(
            obligations[id]
                .binding
                .assumptions
                .iter()
                .any(|assumption| assumption == CLOCK_PROGRESS_ID),
            "missing path premise on {id}"
        );
    }
    for id in [
        "invariant.request_persistence",
        "invariant.k_persistence",
        "invariant.ready_persistence",
        "ranking.lower_bound",
        "clock.sampled_step_scope.feasible",
        "state.waiting.outgoing_coverage",
        "edge.wait_progress.feasible",
        "ranking.decrease.edge.wait_progress",
        "ranking.decrease",
    ] {
        assert!(
            !obligations[id]
                .binding
                .assumptions
                .iter()
                .any(|assumption| assumption == CLOCK_PROGRESS_ID),
            "temporal fairness leaked into state obligation {id}"
        );
    }
    let structural = obligations["automaton.control_location.closed_enum"];
    assert!(structural.binding.transition_relation.is_none());
    assert!(structural.binding.assumptions.is_empty());
    assert!(structural.binding.property_elements.is_empty());
    let transition = obligations["transition.deterministic"];
    assert!(transition.binding.transition_relation.is_some());
    assert!(transition.binding.assumptions.is_empty());
    assert!(transition.binding.property_elements.is_empty());
    let context_feasible = obligations["context.feasible"];
    assert!(context_feasible.binding.transition_relation.is_none());
    assert_eq!(context_feasible.binding.assumptions, ["KRange_M"]);
    let local_rank = obligations["ranking.lower_bound"];
    assert!(local_rank.binding.transition_relation.is_none());
    assert!(local_rank.binding.assumptions.is_empty());
    assert!(local_rank.binding.property_elements.is_empty());

    let mut missing_context = analysis.verification_context.clone();
    missing_context.temporal_fairness.clear();
    let mut missing = unbound.clone();
    assert!(
        bind_automaton_to_ir(
            &mut missing,
            &analysis.frontend,
            &analysis.transition_system,
            &missing_context,
            &analysis.target_property,
        )
        .is_err()
    );

    let mut mutated_context = analysis.verification_context.clone();
    mutated_context.temporal_fairness[0].normalized = "GF(event.other.posedge)".into();
    let mut mutated = unbound;
    assert!(
        bind_automaton_to_ir(
            &mut mutated,
            &analysis.frontend,
            &analysis.transition_system,
            &mutated_context,
            &analysis.target_property,
        )
        .is_err()
    );
}

#[test]
fn proof_binding_revalidates_complete_property_context_transition_and_bundle_timing() {
    let analysis = canonical_analysis();
    let bind = |frontend: &vigil::FrontendIr,
                transition: &vigil::TransitionSystem,
                context: &vigil::VerificationContext,
                property: &vigil::PropertyIr| {
        let mut automaton = build_canonical_automaton().expect("canonical certificate");
        bind_automaton_to_ir(&mut automaton, frontend, transition, context, property)
    };

    let mut property = analysis.target_property.clone();
    property.antecedent = "true".into();
    assert!(
        bind(
            &analysis.frontend,
            &analysis.transition_system,
            &analysis.verification_context,
            &property,
        )
        .is_err()
    );

    let mut context = analysis.verification_context.clone();
    context
        .assumptions
        .iter_mut()
        .find(|assumption| assumption.id == "KStable_M")
        .expect("KStable_M")
        .normalized = "true".into();
    assert!(
        bind(
            &analysis.frontend,
            &analysis.transition_system,
            &context,
            &analysis.target_property,
        )
        .is_err()
    );

    let mut frontend = analysis.frontend.clone();
    frontend
        .assumptions
        .iter_mut()
        .find(|assumption| assumption.id == "ReqsStable_M")
        .expect("ReqsStable_M")
        .source_expression = "true".into();
    assert!(
        bind(
            &frontend,
            &analysis.transition_system,
            &analysis.verification_context,
            &analysis.target_property,
        )
        .is_err()
    );

    let mut transition = analysis.transition_system.clone();
    transition.semantic_mode = "mutated transition".into();
    assert!(
        bind(
            &analysis.frontend,
            &transition,
            &analysis.verification_context,
            &analysis.target_property,
        )
        .is_err()
    );

    let bundle = BoundPredicate::Atom {
        atom: PredicateAtom::AssumptionBundle {
            ids: vec![
                "KStable_M".into(),
                "ReadyIsStable_M".into(),
                "ReqsAreStable_M".into(),
                "ReadyStable_M".into(),
                "ReqsStable_M".into(),
            ],
        },
    };
    let mut in_state = build_canonical_automaton().expect("canonical certificate");
    in_state
        .states
        .iter_mut()
        .find(|state| state.id == "waiting")
        .expect("waiting state")
        .bound_predicate = bundle.clone();
    assert!(
        prove_predicate_automaton(
            &in_state.initial,
            &in_state.goal,
            &in_state.states,
            &in_state.edges,
            &in_state.ranking,
            &in_state.fairness,
            "bundle-in-state",
        )
        .is_err()
    );

    let mut on_async_edge = build_canonical_automaton().expect("canonical certificate");
    on_async_edge
        .edges
        .iter_mut()
        .find(|edge| edge.id == "wait_abort")
        .expect("asynchronous abort")
        .bound_guard = bundle;
    assert!(
        prove_predicate_automaton(
            &on_async_edge.initial,
            &on_async_edge.goal,
            &on_async_edge.states,
            &on_async_edge.edges,
            &on_async_edge.ranking,
            &on_async_edge.fairness,
            "bundle-on-async-edge",
        )
        .is_err()
    );
}

#[test]
fn canonical_certificate_binds_clock_reset_edges_and_replayable_formulas() {
    let automaton = build_canonical_automaton().expect("canonical certificate");
    assert!(automaton.clock_progress.contains("stopped-clock trace"));
    assert!(
        automaton
            .proof
            .clock_model
            .contains("excludes stopped-clock")
    );
    assert!(automaton.proof.objective.contains("sampled steps"));
    assert!(!automaton.spec_sha256.is_empty());
    assert_eq!(
        automaton.spec_sha256,
        automaton.proof.binding.automaton_spec_sha256
    );

    let progress = automaton
        .edges
        .iter()
        .find(|edge| edge.id == "wait_progress")
        .expect("waiting progress edge");
    assert_eq!(progress.timing, EdgeTiming::SampledStep);
    assert!(contains_atom(
        &progress.bound_guard,
        &PredicateAtom::GrantAtK {
            at: SampleRef::Next
        }
    ));
    let abort = automaton
        .edges
        .iter()
        .find(|edge| edge.id == "wait_abort")
        .expect("reset abort edge");
    assert_eq!(abort.timing, EdgeTiming::AsynchronousBeforeNextSample);
    assert!(contains_atom(
        &abort.bound_guard,
        &PredicateAtom::DisableEvent
    ));

    let obligations: BTreeMap<_, _> = automaton
        .proof
        .obligations
        .iter()
        .map(|obligation| (obligation.id.as_str(), obligation))
        .collect();
    let trigger_disable = &obligations["property.trigger.disable_preemption"].binding;
    assert_eq!(trigger_disable.automaton_elements, ["edge:trigger.abort"]);
    let waiting_abort = &obligations["property.waiting.abort_exact"].binding;
    assert_eq!(waiting_abort.automaton_elements, ["edge:wait_abort"]);
    assert!(waiting_abort.assumptions.is_empty());
    assert!(
        waiting_abort
            .property_elements
            .iter()
            .all(|item| !item.contains("clock-progress"))
    );
    for (id, edge) in [
        ("property.waiting.goal_exact", "edge:wait_goal"),
        ("property.waiting.progress_exact", "edge:wait_progress"),
    ] {
        let binding = &obligations[id].binding;
        assert_eq!(binding.automaton_elements, [edge]);
        assert_eq!(binding.assumptions.len(), 6);
        assert!(
            binding
                .assumptions
                .iter()
                .all(|item| item != "clock-progress.clk_i")
        );
        assert!(
            binding
                .property_elements
                .iter()
                .all(|item| !item.contains("clock-progress"))
        );
    }
    for (id, uses_transition) in [
        ("context.normalized_assumptions.joint_feasible", true),
        (
            "context.protocol_assumptions.redundant_in_target_mode",
            false,
        ),
        ("automaton.initial.outgoing_coverage", false),
        ("state.waiting.outgoing_coverage", false),
        ("edge.wait_progress.destination_closure", true),
        ("edge.wait_goal.destination_closure", true),
        ("edge.wait_abort.destination_closure", false),
        ("automaton.goal", false),
        ("ranking.decrease.edge.wait_progress", true),
        ("liveness.sampled_steps.bound_8", false),
    ] {
        let obligation = obligations
            .get(id)
            .unwrap_or_else(|| panic!("missing {id}"));
        assert_eq!(obligation.status, "proved", "{obligation:#?}");
        assert!(obligation.smt2.contains("(check-sat)"));
        assert_eq!(
            obligation.binding.transition_relation.is_some(),
            uses_transition,
            "inexact transition binding on {id}"
        );
        if id.starts_with("context.") {
            assert!(!obligation.binding.assumptions.is_empty());
        } else {
            assert!(!obligation.binding.automaton_elements.is_empty());
        }
        assert!(!obligation.smt2.contains("declare-fun abort"));
    }
    let reset_script = &obligations["edge.wait_abort.destination_closure"].smt2;
    assert!(reset_script.contains("async_reset_event"));
    assert!(reset_script.contains("reset_n_event"));
}

#[test]
fn failed_smt_implication_retains_a_replayable_concrete_model() {
    let obligation = prove_implication(
        "adversarial.false_consequent",
        "(declare-fun a () Bool)",
        "a",
        "false",
    );
    assert_eq!(obligation.status, "failed", "{obligation:#?}");
    assert!(obligation.smt2.contains("(get-model)"));
    let values = &obligation.counterexample[0].values;
    assert!(values["z3_model_values"].contains("define-fun a"));
    assert!(
        run_smt2(&obligation.smt2).is_err(),
        "status-only replay must reject unexpected model output"
    );
    assert_eq!(
        run_smt2(&obligation.smt2.replace("(get-model)\n", ""))
            .unwrap()
            .status,
        "sat"
    );
}
