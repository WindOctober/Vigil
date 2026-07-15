use std::collections::{BTreeMap, BTreeSet};

use vigil::automaton::build_canonical_automaton;
use vigil::dependency::{GraphBuilder, property_slice, property_slice_with_policy};
use vigil::lowering::{ProcStmt, lower_process};
use vigil::proof::{
    ExpectedResult, arbiter_step, check_guard_feasible, check_obligation, prove_implication,
};
use vigil::{DriverIr, EdgeKind, SourceLocation};

fn loc(line: u32) -> SourceLocation {
    SourceLocation {
        file: "tests/fixtures/control_dependencies.sv".into(),
        line,
        column: 3,
    }
}

#[test]
fn conservative_coi_traverses_every_semantic_edge_kind_and_retains_state_sccs() {
    let mut graph = GraphBuilder::default();
    for (ordinal, (source, kind)) in [
        ("data_i", EdgeKind::Data),
        ("guard_i", EdgeKind::Control),
        ("rst_ni", EdgeKind::Reset),
        ("index_i", EdgeKind::Index),
        ("clk_i", EdgeKind::Clock),
        ("comb_i", EdgeKind::SameStep),
        ("previous_q", EdgeKind::NextStep),
        ("other_domain_q", EdgeKind::CrossDomain),
    ]
    .into_iter()
    .enumerate()
    {
        graph.add_edge(
            source,
            "state_q",
            kind,
            if ordinal < 6 {
                "same_step"
            } else {
                "next_step"
            },
            Some(format!("guard-{ordinal}")),
            loc(ordinal as u32 + 1),
            source == "other_domain_q",
        );
    }
    graph.add_edge(
        "state_q",
        "state_q",
        EdgeKind::NextStep,
        "next_step_hold",
        None,
        loc(20),
        false,
    );
    graph.add_edge(
        "state_q",
        "property_goal",
        EdgeKind::Data,
        "same_step",
        None,
        loc(21),
        false,
    );
    graph.add_node("irrelevant_data");
    let graph = graph.finish(&BTreeSet::from([
        "state_q".into(),
        "previous_q".into(),
        "other_domain_q".into(),
    ]));
    let exclusions = BTreeMap::from([(
        "irrelevant_data".into(),
        "not reverse-reachable from property_goal".into(),
    )]);
    let slice = property_slice(&graph, &["property_goal".into()], &exclusions);

    for retained in [
        "data_i",
        "guard_i",
        "rst_ni",
        "index_i",
        "clk_i",
        "comb_i",
        "previous_q",
        "other_domain_q",
        "state_q",
        "property_goal",
    ] {
        assert!(
            slice.retained.iter().any(|name| name == retained),
            "COI dropped semantic predecessor {retained}: {slice:#?}"
        );
    }
    assert_eq!(slice.excluded, ["irrelevant_data"]);
    assert_eq!(
        slice.exclusion_reasons["irrelevant_data"],
        "not reverse-reachable from property_goal"
    );
    assert_eq!(
        slice.policy,
        "conservative_reverse_reachability_over_all_typed_edges"
    );
    assert!(
        graph
            .edges
            .iter()
            .any(|edge| edge.kind == EdgeKind::CrossDomain && edge.conservative)
    );
    assert!(graph.state_sccs.iter().any(|scc| {
        scc.members == ["state_q"] && scc.cyclic && slice.retained_sccs.contains(&scc.id)
    }));
}

#[test]
fn unsupported_dependency_is_overapproximated_or_rejected_fail_closed() {
    let mut unknown_writes = GraphBuilder::default();
    let error = unknown_writes
        .add_conservative_havoc(&["read_i".into()], &[], loc(1))
        .expect_err("unknown may-write set must be rejected");
    assert!(error.contains("no bounded may-write set"));

    let mut bounded = GraphBuilder::default();
    bounded
        .add_conservative_havoc(&["read_a".into(), "read_b".into()], &["q".into()], loc(2))
        .expect("bounded havoc");
    bounded
        .add_conservative_havoc(&[], &["nondet_q".into()], loc(3))
        .expect("nondeterministic bounded write");
    bounded.add_edge(
        "q",
        "goal",
        EdgeKind::Data,
        "same_step",
        None,
        loc(4),
        false,
    );
    bounded.add_edge(
        "nondet_q",
        "goal",
        EdgeKind::Control,
        "same_step",
        None,
        loc(5),
        true,
    );
    let graph = bounded.finish(&BTreeSet::from(["q".into(), "nondet_q".into()]));
    let slice = property_slice(&graph, &["goal".into()], &BTreeMap::new());

    for predecessor in ["read_a", "read_b", "$nondet", "q", "nondet_q"] {
        assert!(slice.retained.iter().any(|name| name == predecessor));
    }
    assert!(
        graph
            .edges
            .iter()
            .filter(|edge| edge.to_name == "q" || edge.to_name == "nondet_q")
            .all(|edge| edge.conservative)
    );
    for predecessor in ["read_a", "read_b", "$nondet"] {
        for kind in [EdgeKind::Data, EdgeKind::SameStep, EdgeKind::NextStep] {
            assert!(
                graph.edges.iter().any(|edge| {
                    edge.from_name == predecessor
                        && edge.to_name == "q"
                        && edge.kind == kind
                        && edge.step_relation.contains("unknown_region")
                        && edge.conservative
                }),
                "bounded unknown-region dependency omitted {predecessor:?} {kind:?}"
            );
        }
    }
}

#[test]
fn unknown_region_summary_preserves_both_scheduling_possibilities() {
    let mut builder = GraphBuilder::default();
    builder
        .add_conservative_havoc(&["source_i".into()], &["opaque_value".into()], loc(6))
        .expect("bounded unknown-region write");
    builder.add_edge(
        "opaque_value",
        "goal",
        EdgeKind::Data,
        "same_step",
        None,
        loc(7),
        false,
    );
    builder
        .add_conservative_transitive_summaries(&BTreeSet::new(), &BTreeSet::from(["goal".into()]))
        .expect("property boundary");
    let graph = builder.finish(&BTreeSet::new());

    for predecessor in ["source_i", "$nondet"] {
        for (kind, relation) in [
            (EdgeKind::SameStep, "transitive_same_step_summary"),
            (EdgeKind::NextStep, "transitive_next_step_summary"),
        ] {
            assert!(
                graph.edges.iter().any(|edge| {
                    edge.from_name == predecessor
                        && edge.to_name == "goal"
                        && edge.kind == kind
                        && edge.step_relation == relation
                        && edge.conservative
                }),
                "unknown scheduling was not preserved as {kind:?}"
            );
        }
    }
}

#[test]
fn direct_same_step_edge_does_not_hide_an_unknown_next_step_path() {
    let mut builder = GraphBuilder::default();
    builder.add_edge(
        "source_i",
        "goal",
        EdgeKind::Data,
        "same_step",
        None,
        loc(8),
        false,
    );
    builder.add_edge(
        "source_i",
        "goal",
        EdgeKind::SameStep,
        "same_step",
        None,
        loc(8),
        false,
    );
    builder
        .add_conservative_havoc(&["source_i".into()], &["opaque_value".into()], loc(9))
        .expect("bounded unknown-region write");
    builder.add_edge(
        "opaque_value",
        "goal",
        EdgeKind::Data,
        "same_step",
        None,
        loc(10),
        false,
    );
    builder
        .add_conservative_transitive_summaries(&BTreeSet::new(), &BTreeSet::from(["goal".into()]))
        .expect("property boundary");
    let graph = builder.finish(&BTreeSet::new());
    assert!(graph.edges.iter().any(|edge| {
        edge.from_name == "source_i"
            && edge.to_name == "goal"
            && edge.kind == EdgeKind::NextStep
            && edge.step_relation == "transitive_next_step_summary"
            && edge.conservative
    }));
}

#[test]
fn guarded_hold_edge_does_not_hide_guard_free_state_feedback_summary() {
    let mut builder = GraphBuilder::default();
    builder.add_edge(
        "q",
        "q_next",
        EdgeKind::Data,
        "same_step",
        None,
        loc(11),
        false,
    );
    builder.add_edge(
        "q_next",
        "q",
        EdgeKind::Data,
        "next_step",
        None,
        loc(12),
        false,
    );
    builder.add_edge(
        "q",
        "q",
        EdgeKind::Data,
        "next_step",
        Some("enable_i is not true".into()),
        loc(13),
        false,
    );
    builder
        .add_conservative_transitive_summaries(&BTreeSet::from(["q".into()]), &BTreeSet::new())
        .expect("state boundary");
    let graph = builder.finish(&BTreeSet::from(["q".into()]));
    for kind in [EdgeKind::Data, EdgeKind::NextStep] {
        assert!(graph.edges.iter().any(|edge| {
            edge.from_name == "q"
                && edge.to_name == "q"
                && edge.kind == kind
                && edge.step_relation == "transitive_next_step_summary"
                && edge.guard.is_none()
                && edge.conservative
        }));
    }
}

#[test]
fn frontend_driver_facts_create_data_control_index_and_step_edges() {
    let driver = DriverIr {
        source_fact_id: "fact.p.0".into(),
        target: "q".into(),
        lhs: "q[index_i]".into(),
        lhs_symbols: vec!["q".into()],
        procedure: "p".into(),
        kind: "nonblocking".into(),
        guard: "enable_i".into(),
        value: "data_i".into(),
        rhs_type: None,
        rhs_symbols: vec!["data_i".into(), "q".into()],
        control_symbols: vec!["enable_i".into()],
        index_symbols: vec!["index_i".into()],
        priority: 0,
        location: loc(30),
        supported: true,
    };
    let mut builder = GraphBuilder::default();
    builder
        .add_driver_dependencies(&driver)
        .expect("bounded frontend driver");
    builder.add_clock_dependency("clk_i", "q", "event.clk_i.posedge", loc(29));
    builder.add_reset_dependency("rst_ni", "q", "event.rst_ni.negedge", "!rst_ni", loc(29));
    let graph = builder.finish(&BTreeSet::from(["q".into()]));
    for (source, kind) in [
        ("data_i", EdgeKind::Data),
        ("data_i", EdgeKind::NextStep),
        ("enable_i", EdgeKind::Control),
        ("index_i", EdgeKind::Index),
        ("clk_i", EdgeKind::Clock),
        ("rst_ni", EdgeKind::Reset),
    ] {
        assert!(
            graph.edges.iter().any(|edge| {
                edge.from_name == source && edge.to_name == "q" && edge.kind == kind
            }),
            "missing {source:?} {kind:?}"
        );
    }
}

#[test]
fn unsupported_driver_always_has_an_explicit_nondeterministic_predecessor() {
    let driver = DriverIr {
        source_fact_id: "fact.unsupported.0".into(),
        target: "q".into(),
        lhs: "q".into(),
        lhs_symbols: vec!["q".into()],
        procedure: "p".into(),
        kind: "blocking_unsupported".into(),
        guard: "true".into(),
        value: "opaque(a)".into(),
        rhs_type: None,
        rhs_symbols: vec!["a".into()],
        control_symbols: vec![],
        index_symbols: vec![],
        priority: 0,
        location: loc(31),
        supported: false,
    };
    let mut builder = GraphBuilder::default();
    builder
        .add_driver_dependencies(&driver)
        .expect("bounded lhs");
    let graph = builder.finish(&BTreeSet::from(["q".into()]));
    assert!(
        graph.edges.iter().any(|edge| {
            edge.from_name == "$nondet" && edge.to_name == "q" && edge.conservative
        })
    );
    assert!(graph.edges.iter().any(|edge| {
        edge.from_name == "$nondet"
            && edge.to_name == "q"
            && edge.kind == EdgeKind::SameStep
            && edge.step_relation == "same_step"
            && edge.conservative
    }));
    assert!(
        !graph.edges.iter().any(|edge| {
            edge.to_name == "q"
                && edge.kind == EdgeKind::NextStep
                && edge.step_relation.contains("unknown_region")
        }),
        "an explicitly blocking unsupported fact must not lose its authoritative scheduling"
    );
    assert!(
        graph
            .edges
            .iter()
            .any(|edge| { edge.from_name == "a" && edge.to_name == "q" && edge.conservative })
    );
}

#[test]
fn conservative_havoc_driver_preserves_both_may_scheduling_classes() {
    for driver_kind in ["conservative_havoc", "explicit_unknown_scheduling"] {
        let driver = DriverIr {
            source_fact_id: format!("fact.{driver_kind}.0"),
            target: "q".into(),
            lhs: "q".into(),
            lhs_symbols: vec!["q".into()],
            procedure: "p".into(),
            kind: driver_kind.into(),
            guard: "enable_i".into(),
            value: "nondet(/* opaque */)".into(),
            rhs_type: None,
            rhs_symbols: vec!["known_i".into()],
            control_symbols: vec!["enable_i".into()],
            index_symbols: vec![],
            priority: 0,
            location: loc(32),
            supported: false,
        };
        let mut builder = GraphBuilder::default();
        builder
            .add_driver_dependencies(&driver)
            .expect("bounded unknown-region driver");
        let graph = builder.finish(&BTreeSet::from(["q".into()]));

        for predecessor in ["known_i", "$nondet"] {
            for (kind, relation) in [
                (EdgeKind::Data, "unknown_region"),
                (EdgeKind::SameStep, "unknown_region_may_same_step"),
                (EdgeKind::NextStep, "unknown_region_may_next_step"),
            ] {
                assert!(
                    graph.edges.iter().any(|edge| {
                        edge.from_name == predecessor
                            && edge.to_name == "q"
                            && edge.kind == kind
                            && edge.step_relation == relation
                            && edge.guard.as_deref() == Some("enable_i")
                            && edge.conservative
                    }),
                    "{driver_kind} dependency omitted {predecessor:?} {kind:?}"
                );
            }
        }
    }
}

#[test]
fn lowered_conservative_havoc_driver_keeps_same_and_next_step_may_edges() {
    let body = ProcStmt::Unsupported {
        construct: "opaque_task".into(),
        may_read: vec!["known_i".into()],
        may_write: vec!["q".into()],
        location: loc(33),
    };
    let lowered = lower_process("p", &body, &BTreeSet::from(["q".into()]));
    let driver = lowered
        .drivers
        .first()
        .expect("lowered conservative-havoc driver");
    assert_eq!(driver.kind, "conservative_havoc");
    assert!(!driver.supported);
    assert_eq!(
        driver.rhs_symbols.iter().cloned().collect::<BTreeSet<_>>(),
        BTreeSet::from(["$nondet".into(), "known_i".into()])
    );

    let mut builder = GraphBuilder::default();
    builder
        .add_driver_dependencies(driver)
        .expect("bounded lowered driver");
    let graph = builder.finish(&BTreeSet::from(["q".into()]));
    for predecessor in ["$nondet", "known_i"] {
        for (kind, relation) in [
            (EdgeKind::Data, "unknown_region"),
            (EdgeKind::SameStep, "unknown_region_may_same_step"),
            (EdgeKind::NextStep, "unknown_region_may_next_step"),
        ] {
            assert!(
                graph.edges.iter().any(|edge| {
                    edge.from_name == predecessor
                        && edge.to_name == "q"
                        && edge.kind == kind
                        && edge.step_relation == relation
                        && edge.conservative
                }),
                "lowerer-to-graph composition omitted {predecessor} {kind:?}"
            );
        }
    }
}

#[test]
fn state_scc_projection_keeps_feedback_through_combinational_equations() {
    let mut builder = GraphBuilder::default();
    builder.add_edge(
        "q",
        "q_d",
        EdgeKind::Data,
        "same_step",
        None,
        loc(40),
        false,
    );
    builder.add_edge(
        "q_d",
        "q",
        EdgeKind::NextStep,
        "next_step",
        None,
        loc(41),
        false,
    );
    let graph = builder.finish(&BTreeSet::from(["q".into()]));
    assert!(
        graph
            .state_sccs
            .iter()
            .any(|scc| { scc.members == ["q"] && scc.cyclic })
    );
}

#[test]
fn transitive_summaries_are_guard_safe_typed_and_do_not_change_the_coi() {
    let mut raw = GraphBuilder::default();
    raw.add_edge(
        "req_i",
        "mask_d",
        EdgeKind::Data,
        "same_step",
        Some("req_i != 0".into()),
        loc(42),
        false,
    );
    raw.add_edge(
        "prio_mask_q",
        "mask_d",
        EdgeKind::Data,
        "same_step",
        Some("ready_i".into()),
        loc(43),
        false,
    );
    raw.add_edge(
        "mask_d",
        "prio_mask_q",
        EdgeKind::Data,
        "next_step",
        Some("rst_ni".into()),
        loc(44),
        false,
    );
    raw.add_edge(
        "prio_mask_q",
        "winner",
        EdgeKind::Data,
        "same_step",
        Some("req_i != 0".into()),
        loc(45),
        false,
    );
    raw.add_edge(
        "winner",
        "gnt_o",
        EdgeKind::Data,
        "same_step",
        Some("ready_i".into()),
        loc(46),
        false,
    );
    let states = BTreeSet::from(["prio_mask_q".into()]);
    let boundaries = BTreeSet::from(["req_i".into(), "gnt_o".into()]);
    let raw_graph = raw.clone().finish(&states);
    raw.add_conservative_transitive_summaries(&states, &boundaries)
        .expect("known graph boundaries");
    let summarized = raw.finish(&states);

    for (from, to, scheduling_kind, relation) in [
        (
            "req_i",
            "prio_mask_q",
            EdgeKind::NextStep,
            "transitive_next_step_summary",
        ),
        (
            "prio_mask_q",
            "prio_mask_q",
            EdgeKind::NextStep,
            "transitive_next_step_summary",
        ),
        (
            "prio_mask_q",
            "gnt_o",
            EdgeKind::SameStep,
            "transitive_same_step_summary",
        ),
    ] {
        for kind in [EdgeKind::Data, scheduling_kind] {
            let edge = summarized
                .edges
                .iter()
                .find(|edge| {
                    edge.from_name == from
                        && edge.to_name == to
                        && edge.kind == kind
                        && edge.step_relation == relation
                })
                .unwrap_or_else(|| panic!("missing typed summary {from} -> {to} ({kind:?})"));
            assert!(edge.conservative);
            assert_eq!(edge.guard, None, "a path summary must not conjoin guards");
        }
    }
    assert!(
        !summarized.edges.iter().any(|edge| {
            edge.from_name == "req_i"
                && edge.to_name == "gnt_o"
                && edge.step_relation.contains("summary")
        }),
        "a summary must not cross through the state boundary"
    );
    for original in &raw_graph.edges {
        assert!(
            summarized.edges.contains(original),
            "source edge was replaced"
        );
    }
    let roots = ["gnt_o".into()];
    assert_eq!(
        property_slice(&raw_graph, &roots, &BTreeMap::new()).retained,
        property_slice(&summarized, &roots, &BTreeMap::new()).retained,
        "summaries derived from existing paths must not change reverse reachability"
    );
}

#[test]
fn reachable_explicit_exclusion_is_rejected_but_explicit_retention_is_closed() {
    let mut builder = GraphBuilder::default();
    builder.add_edge(
        "required_i",
        "goal",
        EdgeKind::Data,
        "same_step",
        None,
        loc(50),
        false,
    );
    builder.add_edge(
        "support_i",
        "explicit_node",
        EdgeKind::Control,
        "same_step",
        None,
        loc(51),
        false,
    );
    let graph = builder.finish(&BTreeSet::new());
    let exclusions = BTreeMap::from([("required_i".into(), "requested".into())]);
    assert!(property_slice_with_policy(&graph, &["goal".into()], &[], &exclusions,).is_err());
    let slice = property_slice_with_policy(
        &graph,
        &["goal".into()],
        &["explicit_node".into()],
        &BTreeMap::new(),
    )
    .expect("sound explicit retention");
    assert!(slice.retained.contains(&"explicit_node".into()));
    assert!(slice.retained.contains(&"support_i".into()));
}

#[test]
fn canonical_automaton_has_checked_coverage_closure_goal_and_ranking() {
    let automaton = build_canonical_automaton().expect("canonical proof must verify");
    assert_eq!(automaton.format, "vigil.predicate-automaton.v1");
    assert_eq!(automaton.initial, "dormant");
    assert_eq!(automaton.goal, "goal");
    assert!(automaton.fairness.is_empty());
    assert_eq!(automaton.proof.status, "verified");
    assert!(automaton.proof.concrete_transition_authoritative);

    let state_ids: BTreeSet<_> = automaton
        .states
        .iter()
        .map(|state| state.id.as_str())
        .collect();
    assert!(state_ids.contains(automaton.initial.as_str()));
    let goal = automaton
        .states
        .iter()
        .find(|state| state.id == automaton.goal)
        .expect("goal state");
    assert!(goal.accepting);
    assert!(goal.predicate.contains("gnt_o[k]"));
    for edge in &automaton.edges {
        assert!(
            state_ids.contains(edge.from.as_str()),
            "bad edge source: {edge:#?}"
        );
        assert!(
            state_ids.contains(edge.to.as_str()),
            "bad edge target: {edge:#?}"
        );
        if let Some(candidate) = &edge.ranking_candidate {
            assert_eq!(candidate, &automaton.ranking.id);
        }
    }

    let obligations: BTreeMap<_, _> = automaton
        .proof
        .obligations
        .iter()
        .map(|obligation| (obligation.id.as_str(), obligation))
        .collect();
    for required in [
        "context.feasible",
        "transition.total",
        "invariant.request_persistence",
        "invariant.k_persistence",
        "automaton.coverage",
        "automaton.closure",
        "automaton.goal",
        "edge.wait_progress.feasible",
        "edge.wait_goal.feasible",
        "ranking.lower_bound",
        "ranking.decrease",
        "ranking.bound",
    ] {
        let obligation = obligations
            .get(required)
            .unwrap_or_else(|| panic!("missing proof obligation {required}"));
        assert_eq!(
            obligation.status, "proved",
            "{required} did not prove: {obligation:#?}"
        );
        assert!(!obligation.solver.is_empty());
        assert!(!obligation.evidence.is_empty());
        assert!(obligation.counterexample.is_empty());
    }
    assert_eq!(automaton.ranking.domain, "natural[0,7]");
    assert_eq!(automaton.ranking.lower_bound, "0");
    assert!(automaton.ranking.decrease_condition.contains("!gnt_o[k]"));
    assert!(!automaton.ranking.concrete_definition.is_empty());
}

#[test]
fn smt_checks_implication_feasibility_and_rejects_constant_rank_with_ceg() {
    let declarations = "(declare-fun a () Bool)\n(declare-fun b () Bool)";
    let implication = prove_implication("bool.implication", declarations, "(and a b)", "a");
    assert_eq!(implication.status, "proved", "{implication:#?}");

    let feasible = check_guard_feasible("guard.feasible", declarations, "(and a b)");
    assert_eq!(feasible.status, "proved", "{feasible:#?}");
    assert_eq!(feasible.discharge_class, "feasibility_sat");
    assert_eq!(feasible.witness.len(), 1, "{feasible:#?}");
    assert!(feasible.counterexample.is_empty());
    let infeasible = check_obligation(
        "guard.infeasible",
        "infeasible_guard",
        "a && !a",
        "(declare-fun a () Bool)\n(assert a)\n(assert (not a))",
        ExpectedResult::Unsat,
    );
    assert_eq!(infeasible.status, "proved", "{infeasible:#?}");

    let rejected = prove_implication(
        "candidate.constant_zero.ranking_decrease",
        "",
        "true",
        "(bvult #x0 #x0)",
    );
    assert_eq!(rejected.status, "failed", "{rejected:#?}");
    assert!(rejected.evidence.contains("solver returned sat"));
    assert!(
        !rejected.counterexample.is_empty() && !rejected.counterexample[0].values.is_empty(),
        "a rejected candidate needs refinement evidence: {rejected:#?}"
    );

    // A concrete non-goal round-robin step witnesses why a constant rank cannot decrease.
    let step = arbiter_step(0x00, 0b0000_0011, true, true);
    assert_eq!(step.winner, Some(0));
    assert_eq!(step.mask_next, 0xfe);
    let target_k = 1u8;
    assert_ne!(step.winner, Some(target_k));
    let constant_rank_before = 0u8;
    let constant_rank_after = 0u8;
    assert!(constant_rank_after >= constant_rank_before);
}
