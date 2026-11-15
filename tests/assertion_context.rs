use vigil::ffi::CompileRequest;
use vigil::frontend::{FrontendError, LoweredDesign, lower};
use vigil::vir::{Design, EdgeKind, ExprId, ExprKind, TemporalExprKind, TimingControlKind};

fn load(source: &str) -> Result<LoweredDesign, FrontendError> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    lower(&CompileRequest {
        allow_hierarchical_const: false,
        source_files: vec![path.display().to_string()],
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec!["dut".into()],
        parameters: vec![],
    })
}

fn signal_name(design: &Design, expression: ExprId) -> &str {
    match design.expression(expression).kind {
        ExprKind::Signal(signal) => &design.signal(signal).name,
        ref other => panic!("expected a resolved signal reference, got {other:?}"),
    }
}

#[test]
fn assertion_defaults_are_resolved_per_scope_and_explicit_clauses_override_them() {
    let loaded = load(
        r#"
module dut(input bit clk, other, cancel, inner_cancel, goal);
    default clocking cb @(posedge clk); endclocking
    default disable iff (cancel);
    Inherited: assert property (s_eventually goal);
    Premise: assume property (goal);
    Covered: cover property (goal);
    Explicit: assert property (@(negedge other) disable iff (1'b0) s_eventually goal);
    if (1) begin : nested
        default disable iff (inner_cancel);
        Inner: assert property (s_eventually goal);
    end
endmodule
"#,
    )
    .unwrap();
    let design = &loaded.design;
    for (name, clock, edge, disable) in [
        ("Inherited", "clk", EdgeKind::PosEdge, Some("cancel")),
        ("Premise", "clk", EdgeKind::PosEdge, Some("cancel")),
        ("Covered", "clk", EdgeKind::PosEdge, Some("cancel")),
        ("Explicit", "other", EdgeKind::NegEdge, None),
        ("Inner", "clk", EdgeKind::PosEdge, Some("inner_cancel")),
    ] {
        let property = design.properties().iter().find(|p| p.name == name).unwrap();
        let TemporalExprKind::Clocking { timing, expression } =
            design.temporal(property.expression).kind
        else {
            panic!("missing resolved clock for {name}");
        };
        let TimingControlKind::SignalEvent {
            edge: actual,
            expression: clock_expr,
            iff: None,
        } = design.timing(timing).kind
        else {
            panic!("unexpected clock for {name}");
        };
        assert_eq!(actual, edge);
        assert_eq!(signal_name(design, clock_expr), clock);
        let TemporalExprKind::DisableIff {
            condition,
            expression: body,
        } = design.temporal(expression).kind
        else {
            panic!("missing resolved disable for {name}");
        };
        if let Some(expected) = disable {
            assert_eq!(signal_name(design, condition), expected);
        } else {
            let ExprKind::Constant(ref value) = design.expression(condition).kind else {
                panic!("explicit disable was replaced by the default");
            };
            assert_eq!(value.value, [0]);
        }
        assert!(!matches!(
            design.temporal(body).kind,
            TemporalExprKind::DisableIff { .. }
        ));
    }
}

#[test]
fn default_disable_does_not_inherit_the_property_clock() {
    let source = r#"module dut(input bit clk, other, cancel, goal);
        default disable iff ($rose(cancel));
        A: assert property (@(posedge clk) s_eventually goal);
    endmodule"#;
    assert!(load(source).is_err());
    let loaded = load(&source.replace("$rose(cancel)", "$rose(cancel, @(negedge other))")).unwrap();
    let design = &loaded.design;
    let TemporalExprKind::Clocking { expression, .. } =
        design.temporal(design.properties()[0].expression).kind
    else {
        panic!()
    };
    let TemporalExprKind::DisableIff { condition, .. } = design.temporal(expression).kind else {
        panic!()
    };
    let ExprKind::SampledValue(vigil::vir::SampledValueExpr::ValueChange {
        clock: vigil::vir::SamplingClock::Resolved(timing),
        ..
    }) = design.expression(condition).kind
    else {
        panic!("missing sampled disable")
    };
    let TimingControlKind::SignalEvent {
        edge, expression, ..
    } = design.timing(timing).kind
    else {
        panic!()
    };
    assert_eq!(edge, EdgeKind::NegEdge);
    assert_eq!(signal_name(design, expression), "other");
}

#[test]
fn missing_clocks_and_clocking_variables_remain_unsupported() {
    assert!(
        load("module dut(input bit goal); A: assert property (s_eventually goal); endmodule")
            .is_err()
    );
    let error = load(
        r#"module dut(input bit clk, goal);
        default clocking cb @(posedge clk); input goal; endclocking
        A: assert property (s_eventually goal);
    endmodule"#,
    )
    .unwrap_err()
    .to_string();
    assert!(error.contains("clocking block members"), "{error}");
}
