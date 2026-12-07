use vigil::ffi::CompileRequest;
use vigil::frontend::{FrontendError, LoweredDesign, Lowering, lower};
use vigil::vir::{Design, EdgeKind, ExprId, ExprKind, TemporalExprKind, TimingControlKind};

fn load(source: &str) -> Result<LoweredDesign, FrontendError> {
    load_with(source, lower)
}

fn load_with(
    source: &str,
    run: impl FnOnce(&CompileRequest) -> Result<LoweredDesign, FrontendError>,
) -> Result<LoweredDesign, FrontendError> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    run(&CompileRequest {
        allow_hierarchical_const: false,
        source_files: vec![path.display().to_string()],
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec!["dut".into()],
        parameters: vec![],
    })
}

#[test]
fn target_projection_skips_only_wholly_observational_initial_delays() {
    let source = |body: &str| {
        format!(
            "module dut(input bit clk, a, output int q);
             timeunit 1ns; timeprecision 1ps;
             function automatic int next_delay(); q++; return 1; endfunction
             Goal: assert property (@(posedge clk) s_eventually a);
             initial begin {body} end endmodule"
        )
    };
    let projected = |body, name: &str| {
        load_with(&source(body), |req| {
            Lowering::for_targets(&[name.to_owned()]).design(req)
        })
    };
    let diagnostic = "#1ps; Check: assert (a) else begin $error(\"at %t\", $time); end";
    let design = projected(diagnostic, "Goal").unwrap().design;
    assert!(design.properties().iter().any(|p| p.name == "Goal"));

    // The same delay is still unsupported when the observer is selected, or
    // its process can constrain or change an execution of the selected target.
    for (body, name) in [
        (diagnostic, "Check"),
        ("#1ps; assume (a);", "Goal"),
        ("#1ps; Check: assert (a); q = 1;", "Goal"),
        ("#1ps; Check: assert (q++ == 0);", "Goal"),
        ("#1ps; Check: assert (a) else $error(\"%d\", q++);", "Goal"),
        ("#(next_delay()); Check: assert (a);", "Goal"),
    ] {
        let err = projected(body, name).unwrap_err();
        assert!(err.to_string().contains("timing Delay"), "{body}: {err}");
    }
    let err = load(&source(diagnostic)).unwrap_err();
    assert!(err.to_string().contains("timing Delay"), "{err}");
}

fn signal_name(design: &Design, expression: ExprId) -> &str {
    match design.expression(expression).kind {
        ExprKind::Signal(signal) => &design.signal(signal).name,
        ref other => panic!("expected a resolved signal reference, got {other:?}"),
    }
}

#[test]
fn procedural_attempts_needing_a_queue_or_value_capture_are_not_hoisted() {
    for (stmt, reason) in [
        (
            "A: assert property (@(posedge other) s_eventually a);",
            "cross-clock",
        ),
        ("A: assert property (s_eventually const'(a));", "capture"),
    ] {
        let error = load(&format!(
            "module dut(input bit clk, other, a); always @(posedge clk) begin {stmt} end endmodule"
        ))
        .unwrap_err();
        assert!(error.to_string().contains(reason), "{error}");
    }
}

#[test]
fn static_assertions_reject_const_cast_current_value_capture() {
    let error = load(
        r#"
module dut(input bit clk);
    bit q = 0;
    always @(posedge clk) q <= !q;
    A: assert property (@(posedge clk) s_eventually (const'(q) == q));
endmodule
"#,
    )
    .unwrap_err();
    assert!(error.to_string().contains("const'"), "{error}");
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
fn sibling_instances_keep_their_own_clock_and_disable_in_assertion_actions() {
    use vigil::vir::{SampledValueExpr, SamplingClock, Statement};
    let loaded = load(
        r#"module leaf(input bit clk, rst, a);
        default clocking cb @(negedge clk); endclocking
        default disable iff (rst);
        if (1) begin : checks
            A: assert property (@(posedge clk) a) else $error("old=%b", $past(a));
            B: assert property (a) else $error("old=%b", $past(a));
        end
    endmodule
    module dut(input bit ca, cb, ra, rb, a);
        leaf x(ca, ra, a), y(cb, rb, a);
    endmodule"#,
    )
    .unwrap();
    let d = &loaded.design;
    let port = |id| {
        let ExprKind::Signal(s) = d.expression(id).kind else {
            panic!("expected port")
        };
        d.signal(d.resolve_input_alias(s).unwrap()).name.as_str()
    };
    let mut domains = Vec::new();
    for p in d.properties() {
        let TemporalExprKind::Clocking { timing, expression } = d.temporal(p.expression).kind
        else {
            panic!("missing clock")
        };
        let TimingControlKind::SignalEvent {
            expression: clk,
            edge,
            ..
        } = d.timing(timing).kind
        else {
            panic!("missing edge")
        };
        let TemporalExprKind::DisableIff { condition, .. } = d.temporal(expression).kind else {
            panic!("missing instance default disable")
        };
        let Statement::Expression(err) = *d.statement(p.actions.fail.unwrap()) else {
            panic!("missing diagnostic")
        };
        let ExprKind::DiagnosticCall { arguments, .. } = &d.expression(err).kind else {
            panic!("missing diagnostic call")
        };
        assert!(matches!(d.expression(arguments[1]).kind,
            ExprKind::SampledValue(SampledValueExpr::Past { clock: SamplingClock::Resolved(id), .. }) if id == timing));
        assert_eq!(
            edge,
            if p.name == "A" {
                EdgeKind::PosEdge
            } else {
                EdgeKind::NegEdge
            }
        );
        domains.push((p.name.as_str(), port(clk), port(condition)));
    }
    domains.sort_unstable();
    assert_eq!(
        domains,
        [
            ("A", "ca", "ra"),
            ("A", "cb", "rb"),
            ("B", "ca", "ra"),
            ("B", "cb", "rb")
        ]
    );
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
fn formatted_text_used_as_a_value_is_not_erased() {
    let err = load(
        r#"module dut(input bit clk, input int data);
        A: assert property (@(posedge clk) $sformatf("%0d", data) == "10");
    endmodule"#,
    )
    .unwrap_err();
    assert!(
        err.to_string()
            .contains("unsupported system call $sformatf"),
        "{err}"
    );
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

#[test]
fn random_draws_are_not_pure_assertion_predicates_or_seeded_calls() {
    let d = load(
        "module dut(input bit clk); A: assert property (@(posedge clk) $urandom() != 0); endmodule",
    )
    .unwrap()
    .design;
    let err = vigil::logic::source::SourceContract::read(&d, d.properties()[0].id).unwrap_err();
    assert!(err.contains("$urandom"), "{err}");
    let err = load("module dut; int v; initial v = $urandom(42); endmodule").unwrap_err();
    assert!(
        err.to_string().contains("seeded system call $urandom"),
        "{err}"
    );
}

#[test]
fn fatal_fail_actions_accept_read_only_structural_arguments() {
    let d = load(
        r#"module dut(input bit clk, ok, i);
        struct packed { bit [3:0] field; } arr[2];
        Named: assert property (@(posedge clk) ok) else $fatal(1, "%h", arr[i]);
        assert property (@(posedge clk) ok) else $fatal(1, "%h", arr[i].field[2:1]);
    endmodule"#,
    )
    .unwrap()
    .design;
    assert_eq!(d.properties().len(), 2);
    for property in d.properties() {
        vigil::logic::source::SourceContract::read(&d, property.id).unwrap();
    }
    vigil::symbolic::transition::TransitionSystem::from_design(&d).unwrap();
}

#[test]
fn unsupported_unnamed_action_identifies_its_source() {
    for directive in ["assert", "assume"] {
        let source = format!(
            r#"module dut(input bit clk, ok);
            Goal: assert property (@(posedge clk) ok);
            {directive} property (@(posedge clk) ok) $fatal(1, "passed");
        endmodule"#
        );
        let d = load(&source).unwrap().design;
        let location = format!("design.sv:{}", source.rfind(directive).unwrap());
        let goal = d.properties().iter().find(|p| p.name == "Goal").unwrap();
        let err = vigil::logic::source::SourceContract::read(&d, goal.id).unwrap_err();
        assert!(
            err.starts_with("unsupported source assertion actions: ") && err.ends_with(&location),
            "{err}"
        );
        if directive == "assume" {
            let err = vigil::symbolic::transition::TransitionSystem::from_design(&d)
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("unsupported source assumption actions: ") && err.ends_with(&location),
                "{err}"
            );
        }
    }
}
