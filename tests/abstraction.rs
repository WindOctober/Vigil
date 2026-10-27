use std::path::PathBuf;
use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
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
            include_dirs: vec![
                root.join("benchmark/Liveness/opentitan-fpv/upstream/hw/ip/prim/rtl")
                    .display()
                    .to_string(),
            ],
            defines: vec!["FORMAL_LFSR_RETURN".into()],
            top_modules: vec!["prim_lfsr".into()],
            parameters: vec![format!("LfsrDw={width}")],
        };
        let result = lower_with_model(&request, include_str!("../examples/lfsr.sva"), "lfsr.sva");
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
        assert_eq!(contract.clock_progress, Some(timing));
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
        assert_eq!(
            contract
                .assumptions
                .iter()
                .map(|p| p.name.as_str())
                .collect::<Vec<_>>(),
            [
                "ResetInactive",
                "ContinuouslyEnabled",
                "NoExternalSeed",
                "NoEntropy"
            ]
        );
        assert_eq!(contract.initial_assumptions[0].name, "KnownInitialState");
        assert_eq!(contract.requirements[0].name, "Configuration");
        let zero = graph.find_node("Zero").unwrap();
        assert_eq!(
            graph
                .successors(zero)
                .map(|e| graph.nodes()[e.to.0].name.as_str())
                .collect::<Vec<_>>(),
            ["Zero", "Seed"]
        );
        let seed = graph.find_node("Seed").unwrap();
        let ExprKind::Binary { left, .. } = design.expression(graph.nodes()[seed.0].predicate).kind
        else {
            panic!()
        };
        let ExprKind::Signal(q) = design.expression(left).kind else {
            panic!()
        };
        assert_eq!(design.signal(q).name, "lfsr_q");
        assert!(graph.nodes().iter().all(|node| node.initial));
        let missing_target =
            include_str!("../examples/lfsr.sva").replace("ReturnToOne_A", "Missing_A");
        assert!(
            lower_with_model(&request, &missing_target, "lfsr.sva")
                .unwrap_err()
                .to_string()
                .contains("vig_target")
        );
        let mut wrong_polynomial = request;
        wrong_polynomial.parameters.push("CustomCoeffs=128".into());
        assert!(
            lower_with_model(
                &wrong_polynomial,
                include_str!("../examples/lfsr.sva"),
                "lfsr.sva"
            )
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
        (* vig_assume *) property Enabled; enable === 1'b1; endproperty
        (* vig_initial_assume *) property Known; !$isunknown(q); endproperty
        (* vig_require *) property Width; W == 16; endproperty"
    ));
    let lowered = read(&text).unwrap();
    assert!(lowered.graph.contract().target.is_none());
    assert!(lowered.graph.contract().clock_progress.is_none());
    for body in ["W == 8", "enable", "1'bx"] {
        assert!(
            read(&model(&format!(
                "{nodes} (* vig_require *) property Bad; {body}; endproperty"
            )))
            .is_err()
        );
    }
    assert!(read(&text.replace("vig_assume", "vig_assume, vig_node")).is_err());
    assert!(read(&text.replace("vig_scope", "vig_clock_progress, vig_scope")).is_err());
}

#[test]
fn eight_bit_reference_recurrence_has_one_nonzero_cycle_and_recovers_zero() {
    // Independent sanity check of the documented recurrence, not VIR execution
    // or a certificate that the RTL / abstract transition relation is equivalent.
    fn next(q: u8) -> u8 {
        if q == 0 {
            1
        } else {
            (q >> 1) ^ if q & 1 != 0 { 0xb8 } else { 0 }
        }
    }
    let mut seen = std::collections::HashSet::new();
    let mut q = 1;
    while seen.insert(q) {
        q = next(q);
    }
    assert_eq!(q, 1);
    assert_eq!(seen, (1..=255).collect());
    assert_eq!(next(0), 1);
}
