use std::path::PathBuf;
use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
mod common;
use vigil::vir::{
    BinaryOp, EdgeKind, ExprKind, TemporalExprKind, TimingControlKind, UnaryTemporalOp, VirType,
};

fn request() -> CompileRequest {
    CompileRequest {
        source_files: vec![
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/abstraction_design.sv")
                .display()
                .to_string(),
        ],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec!["graph_a".into(), "graph_b".into()],
        parameters: vec![],
    }
}

fn model(members: &str) -> String {
    format!("(* vig_scope = \"graph_b\" *) module Abstraction; {members} endmodule")
}

fn read(source: &str) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    lower_with_model(&request(), source, "test-model.sva")
}

#[test]
fn scc_filtering_preserves_prefix_reachability_and_ignores_empty_transition_selections() {
    let loaded = read(&model(r#"
        (* vig_node, vig_initial *) property Prefix; 1'b1; endproperty
        (* vig_node *) property A; 1'b1; endproperty
        (* vig_node *) property B; 1'b1; endproperty
        (* vig_node *) property Unreachable; 1'b1; endproperty
        (* vig_edge, vig_from="Prefix", vig_to="A" *) property Enter; 1'b1; endproperty
        (* vig_edge, vig_from="A", vig_to="B" *) property AB; 1'b1; endproperty
        (* vig_edge, vig_from="B", vig_to="A" *) property BA; 1'b1; endproperty
        (* vig_edge, vig_from="Unreachable", vig_to="Unreachable" *) property UU; 1'b1; endproperty
        (* vig_edge, vig_from="A", vig_to="Unreachable", vig_transitions="none" *) property Empty; 1'b1; endproperty
    "#)).unwrap();
    let graph = &loaded.graph;
    let admitted: Vec<_> = graph.nodes().iter().map(|n| n.name != "Prefix").collect();
    let components = vigil::verification::scc::components(graph, &admitted, true);
    let names: Vec<Vec<_>> = components
        .iter()
        .map(|c| {
            c.iter()
                .map(|&id| graph.nodes()[id].name.as_str())
                .collect()
        })
        .collect();
    assert_eq!(names, vec![vec!["A", "B"]]);
    assert!(vigil::verification::scc::cyclic(graph, &components[0]));
}

#[test]
fn witness_attributes_bind_an_ordered_closed_walk_in_the_same_graph() {
    let graph = model(
        r#"
        (* vig_node, vig_initial *) property A; 1'b1; endproperty
        (* vig_node *) property B; 1'b1; endproperty
        (* vig_edge, vig_from="A", vig_to="B" *) property AB; 1'b1; endproperty
        (* vig_edge, vig_from="B", vig_to="B" *) property BB; 1'b1; endproperty"#,
    );
    let bind = |attrs| read(&format!("(* {attrs} *) {graph}"));
    assert!(
        bind(r#"vig_clause="c", vig_prefix="AB", vig_cycle="BB, BB", vig_recurrent="B""#).is_ok()
    );
    for (attrs, message) in [
        (r#"vig_cycle="BB""#, "vig_clause"),
        (r#"vig_prefix="AB""#, "require vig_cycle"),
        (r#"vig_clause="c", vig_cycle="""#, "nonempty"),
        (r#"vig_clause="c", vig_cycle="B""#, "unknown lasso edge"),
        (r#"vig_clause="c", vig_cycle="BB,""#, "unknown lasso edge"),
        (r#"vig_clause="c", vig_cycle="AB""#, "open cycle"),
        (
            r#"vig_clause="c", vig_prefix="BB", vig_cycle="AB,BB""#,
            "disconnected",
        ),
        (
            r#"vig_clause="c", vig_cycle="BB", vig_recurrent="AB""#,
            "unknown recurrent node",
        ),
    ] {
        let error = bind(attrs).unwrap_err().to_string();
        assert!(error.contains(message), "{attrs}: {error}");
    }
}

#[test]
fn transition_references_are_typed_and_restricted_to_edges() {
    use vigil::abstraction::TransitionSelection;
    use vigil::symbolic::transition::TransitionId;
    let nodes = "(* vig_node, vig_initial *) property A; 1'b1; endproperty";
    let edge = |selection: &str| {
        model(&format!(
            r#"{nodes}
        (* vig_edge, vig_from="A", vig_to="A", vig_transitions="{selection}" *)
        property Step; 1'b1; endproperty"#
        ))
    };
    let lowered = read(&edge("T0, T1")).unwrap();
    assert_eq!(
        lowered.graph.edges()[0].transitions,
        TransitionSelection::Only(vec![TransitionId(0), TransitionId(1)])
    );
    for (selection, expected) in [
        ("*", TransitionSelection::All),
        ("none", TransitionSelection::Only(vec![])),
        ("T0", TransitionSelection::Only(vec![TransitionId(0)])),
    ] {
        let lowered = read(&edge(selection)).unwrap();
        assert_eq!(lowered.graph.edges()[0].transitions, expected);
    }
    let omitted = read(&edge("*").replace(", vig_transitions=\"*\"", "")).unwrap();
    assert_eq!(
        omitted.graph.edges()[0].transitions,
        TransitionSelection::All
    );
    for invalid in ["", " ", "T0,", "T0,T0", "T00", "-1", "T4294967296", "T0,*"] {
        assert!(read(&edge(invalid)).is_err(), "accepted {invalid:?}");
    }
    assert!(
        read(&model(&nodes.replace(
            "vig_initial",
            "vig_initial, vig_transitions=\"T0\""
        )))
        .is_err()
    );
    assert!(
        read(&model(&format!(
            r#"{nodes}
        (* vig_require, vig_transitions="T0" *) property Width; W == 16; endproperty"#
        )))
        .is_err()
    );
}

#[test]
fn predicates_share_instance_storage_types_and_source_locations_with_rtl() {
    let lowered = read(&model(
        r#"
        (* vig_edge, vig_from="Idle", vig_to="Busy" *)
        property Start; enable; endproperty
        (* vig_node, vig_initial=1 *)
        property Idle; q === 16'h0000; endproperty
        (* vig_node *)
        property Busy; q !== 16'h0000; endproperty
        (* vig_edge, vig_from="Idle", vig_to="Busy" *)
        property Alternative; !enable; endproperty
        (* vig_edge, vig_from="Busy", vig_to="Busy" *)
        property Stay; 1'b1; endproperty
    "#,
    ))
    .unwrap();
    let graph = &lowered.graph;
    let design = &lowered.design.design;
    let idle = graph.find_node("Idle").unwrap();
    let busy = graph.find_node("Busy").unwrap();
    assert_eq!(
        graph.initial_nodes().map(|(id, _)| id).collect::<Vec<_>>(),
        [idle]
    );
    assert_eq!(
        graph
            .successors(idle)
            .map(|e| (e.name.as_str(), e.to))
            .collect::<Vec<_>>(),
        [("Start", busy), ("Alternative", busy)]
    );
    assert_eq!(graph.successors(busy).next().unwrap().to, busy);
    let ExprKind::Binary {
        op: BinaryOp::CaseEqual,
        left,
        right,
    } = design.expression(graph.nodes()[idle.0].predicate).kind
    else {
        panic!("predicate structure lost")
    };
    let ExprKind::Signal(q) = design.expression(left).kind else {
        panic!("predicate is not bound to RTL")
    };
    let signal = design.signal(q);
    assert_eq!(signal.name, "q");
    assert_eq!(signal.scope, graph.scope());
    let VirType::PackedArray { element, range, .. } = &signal.ty else {
        panic!("packed RTL type lost")
    };
    assert_eq!((range.left, range.right), (15, 0));
    assert!(
        matches!(**element, VirType::Integral { width, four_state: true, .. } if width.get() == 1)
    );
    let mut literal = right;
    while let ExprKind::Cast { value, .. } = design.expression(literal).kind {
        literal = value;
    }
    let ExprKind::Constant(ref bits) = design.expression(literal).kind else {
        panic!("literal lost")
    };
    assert_eq!(bits.width.get(), 16);
    let ExprKind::Signal(enable) = design.expression(graph.edges()[0].guard).kind else {
        panic!("guard binding lost")
    };
    assert_eq!(design.signal(enable).scope, signal.scope);
    let location = graph.nodes()[idle.0].source.as_ref().unwrap();
    assert!(lowered.design.source_files[location.file as usize].ends_with("test-model.sva"));
    assert!(location.end > location.start);
}

#[test]
fn model_structure_errors_do_not_publish_partial_graphs() {
    let cases = [
        ("", "initial node"),
        (
            "(* vig_node *) property A; 1'b1; endproperty",
            "initial node",
        ),
        (
            "(* vig_node, vig_initial *) property A; 1'b1; endproperty\n\
         (* vig_node *) property A; 1'b0; endproperty",
            "duplicate model property",
        ),
        (
            "(* vig_node, vig_initial *) property A; 1'b1; endproperty\n\
         (* vig_edge, vig_from=\"A\", vig_to=\"Missing\" *) property E; 1'b1; endproperty",
            "unknown node",
        ),
        (
            "(* vig_node, vig_inital *) property A; 1'b1; endproperty",
            "unsupported model attribute",
        ),
        (
            "(* vig_node, vig_node, vig_initial *) property A; 1'b1; endproperty",
            "duplicate model attribute",
        ),
        (
            "(* vig_node, vig_edge *) property A; 1'b1; endproperty",
            "exactly one",
        ),
        (
            "(* vig_node, vig_initial=2 *) property A; 1'b1; endproperty",
            "requires 0 or 1",
        ),
        ("logic x;", "annotated property"),
    ];
    for (members, diagnostic) in cases {
        let error = read(&model(members)).unwrap_err().to_string();
        assert!(error.contains(diagnostic), "{members}: {error}");
    }
    let error = read(
        &model("(* vig_node, vig_initial *) property A; 1'b1; endproperty")
            .replace("graph_b", "missing"),
    )
    .unwrap_err();
    assert!(error.to_string().contains("vig_scope"));
    assert!(
        read(include_str!("fixtures/abstraction.sva"))
            .unwrap_err()
            .to_string()
            .contains("vig_scope")
    );
}

#[test]
fn state_properties_reject_temporal_effectful_and_unbound_expressions() {
    for body in [
        "q",
        "unknown_signal",
        "@(posedge enable) q == 0",
        "disable iff (!enable) q == 0",
        "(q == 0) |=> (q == 1)",
        "(q == 0)[*2]",
        "$past(q) == 0",
        "$sampled(q) == 0",
        "++q == 0",
        "(q = 0) == 0",
        "$random == 0",
        "1'b1 || ($sampled(q) == 0)",
    ] {
        let text = model(&format!(
            "(* vig_node, vig_initial *) property A; {body}; endproperty"
        ));
        assert!(
            read(&text).is_err(),
            "accepted invalid state predicate: {body}"
        );
    }
    for members in [
        "(* vig_node, vig_initial *) property A(logic a); a; endproperty",
        "(* vig_node, vig_initial *) property A; int x; q == 0; endproperty",
        "(* vig_node, vig_initial *) property A; B; endproperty\n\
         (* vig_node *) property B; q == 0; endproperty",
    ] {
        assert!(read(&model(members)).is_err(), "accepted {members}");
    }
    assert!(read("module broken;").is_err());
    assert!(read("module broken;\0endmodule").is_err());
    assert!(
        read(&model(
            "(* vig_node, vig_initial *) property A; $isunknown(q); endproperty"
        ))
        .is_ok()
    );
}

#[test]
fn real_lfsr_contract_preserves_target_clock_and_strong_eventuality() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for width in [8, 32] {
        let request = CompileRequest {
            source_files: vec![
                root.join("benchmark/Liveness/opentitan-fpv/local/prim_lfsr.sv")
                    .display()
                    .to_string(),
            ],
            allow_hierarchical_const: false,
            include_dirs: vec![
                root.join("benchmark/Liveness/opentitan-fpv/upstream/hw/ip/prim/rtl")
                    .display()
                    .to_string(),
            ],
            defines: vec!["FORMAL_LFSR_RETURN".into()],
            top_modules: vec!["prim_lfsr".into()],
            parameters: vec![format!("LfsrDw={width}")],
        };
        let result = common::lower(&request, common::lfsr_model(), "lfsr.sva", None);
        if width != 8 {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("configuration requirement failed")
            );
            continue;
        }
        let lowered = result.unwrap();
        let graph = &lowered.graph;
        let design = &lowered.design.design;
        let contract = graph.contract();
        let target = design.property(contract.target.unwrap());
        assert_eq!(target.name, "ReturnToOne_A");
        let TemporalExprKind::Clocking { timing, expression } =
            design.temporal(target.expression).kind
        else {
            panic!("clock lost")
        };
        assert!(!contract.temporal.is_empty());
        assert!(matches!(
            design.timing(timing).kind,
            TimingControlKind::SignalEvent {
                edge: EdgeKind::PosEdge,
                ..
            }
        ));
        let TemporalExprKind::DisableIff { expression, .. } = design.temporal(expression).kind
        else {
            panic!("reset disable lost")
        };
        assert!(matches!(
            design.temporal(expression).kind,
            TemporalExprKind::Unary {
                op: UnaryTemporalOp::SEventually,
                ..
            }
        ));
        assert!(
            contract
                .assumptions
                .iter()
                .all(|condition| condition.source.is_some())
        );
        assert_eq!(contract.requirements[0].name, "Configuration");
        let missing_target = common::lfsr_model().replace("ReturnToOne_A", "Missing_A");
        assert!(
            lower_with_model(&request, &missing_target, "lfsr.sva")
                .unwrap_err()
                .to_string()
                .contains("vig_target")
        );
        let mut wrong_polynomial = request;
        wrong_polynomial.parameters.push("CustomCoeffs=128".into());
        assert!(
            lower_with_model(&wrong_polynomial, common::lfsr_model(), "lfsr.sva")
                .unwrap_err()
                .to_string()
                .contains("configuration requirement failed")
        );
    }
}

#[test]
fn contract_roles_remain_separate_and_configuration_checks_cannot_assume_symbolic_facts() {
    let nodes = "(* vig_node, vig_initial *) property A; 1'b1; endproperty";
    let text = model(&format!(
        "{nodes}
        (* vig_require *) property Width; W == 16; endproperty"
    ));
    let lowered = read(&text).unwrap();
    assert!(lowered.graph.contract().target.is_none());
    assert!(lowered.graph.contract().temporal.is_empty());
    for body in ["W == 8", "enable", "1'bx"] {
        assert!(
            read(&model(&format!(
                "{nodes} (* vig_require *) property Bad; {body}; endproperty"
            )))
            .is_err()
        );
    }
    for attribute in ["vig_assume", "vig_initial_assume", "vig_clock_progress"] {
        assert!(read(&text.replace("vig_require", attribute)).is_err());
    }
}

#[test]
fn scoped_lemma_attributes_validate_role_names_and_witness_mode() {
    let bind = |role: &str, attr: &str| {
        read(&model(&format!(
            r#"
        (* vig_node, vig_initial *) property N; 1'b1; endproperty
        (* vig_edge, vig_from="N", vig_to="N" *) property E; 1'b1; endproperty
        (* {role}, {attr} *) property Extra; 1'b1; endproperty
        (* vig_lemma *) property L; 1'b1; endproperty"#
        )))
    };
    for (role, attr, message) in [
        (
            "vig_node",
            r#"vig_using="missing""#,
            "unknown state lemma: missing",
        ),
        (
            "vig_rank,vig_region=\"N\"",
            r#"vig_using="L, L""#,
            "duplicate lemma dependency: L",
        ),
        ("vig_node", r#"vig_using="L,""#, "empty lemma dependency"),
        (
            "vig_node",
            r#"vig_using="L, , L""#,
            "empty lemma dependency",
        ),
        ("vig_node", r#"vig_rule="implication""#, "vig_rule"),
        ("vig_node", "vig_using=0", "requires a string literal"),
    ] {
        let error = bind(role, attr).unwrap_err().to_string();
        assert!(error.contains(message), "{error}");
    }
    for role in [
        "vig_require",
        "vig_invariant",
        "vig_rank_part",
        "vig_precheck_support",
        "vig_activation",
    ] {
        let error = bind(role, r#"vig_using="""#).unwrap_err().to_string();
        assert!(error.contains("vig_using"), "{error}");
    }
    let graph = model(
        r#"(* vig_node, vig_initial *) property N; 1'b1; endproperty
        (* vig_edge, vig_from="N",vig_to="N" *) property E; 1'b1; endproperty"#,
    );
    let witness = format!(r#"(* vig_cycle="E",vig_clause="C" *) {graph}"#);
    for role in ["vig_node", "vig_edge", "vig_cycle"] {
        let error = read(&witness.replace(role, &format!(r#"vig_using="",{role}"#)))
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("state lemmas are not witness constraints"),
            "{error}"
        );
    }
}

#[test]
fn prefix_segments_validate_connectivity_and_query_budgets() {
    let graph = model(
        r#"(* vig_node, vig_initial *) property A; 1'b1; endproperty
        (* vig_node *) property B; 1'b1; endproperty
        (* vig_edge, vig_from="A",vig_to="A" *) property E; 1'b1; endproperty
        (* vig_edge, vig_from="B",vig_to="B" *) property F; 1'b1; endproperty"#,
    );
    let bind = |prefix: &str, cycle: &str, recurrent: bool| {
        let region = if recurrent {
            r#",vig_recurrent="A""#
        } else {
            ""
        };
        read(&format!(
            r#"(* vig_clause="C",vig_prefix="{prefix}",vig_cycle="{cycle}"{region} *) {graph}"#
        ))
    };
    for (prefix, why) in [
        ("E;;E", "empty"),
        (";E", "empty"),
        ("E;", "empty"),
        ("E; ;E", "empty"),
        ("E;,E", "unknown lasso edge"),
        ("E;F", "disconnected"),
    ] {
        assert!(
            bind(prefix, "E", false)
                .unwrap_err()
                .to_string()
                .contains(why)
        );
    }
    let steps = |n| vec!["E"; n].join(",");
    let full = steps(128);
    assert!(bind("", &full, false).is_ok());
    assert!(bind(&format!("{full};E"), "E", false).is_ok());
    assert!(bind(&format!("E;{full}"), &full, true).is_ok());
    for (p, c, r) in [
        (format!("E;{full}"), "E".into(), false),
        (format!("{},E;E", full), "E".into(), true),
        (full.clone(), "E".into(), true),
        ("E;E".into(), steps(129), true),
    ] {
        assert!(bind(&p, &c, r).unwrap_err().to_string().contains("128"));
    }
    assert!(bind(&vec![full.clone(); 63].join(";"), &full, true).is_ok());
    assert!(
        bind(&vec![full; 64].join(";"), "E", true)
            .unwrap_err()
            .to_string()
            .contains("8192")
    );
}
