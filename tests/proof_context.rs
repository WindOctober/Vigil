use vigil::ffi::CompileRequest;
use vigil::frontend::{FrontendError, LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::TransitionSystem;
use vigil::vir::{TemporalExprKind, UnaryTemporalOp};

fn load(source: &str, scope: &str) -> Result<LoweredModel, FrontendError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    let request = CompileRequest {
        source_files: vec![path.display().to_string()],
        allow_hierarchical_const: false,
        top_modules: vec!["dut".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    };
    let model = format!(
        r#"(* vig_scope="{scope}", vig_target="Live" *) module Proof;
        (* vig_node, vig_initial *) property All; 1'b1; endproperty
        (* vig_edge, vig_from="All", vig_to="All" *) property Step; 1'b1; endproperty
        endmodule"#
    );
    lower_with_model(&request, &model, "proof.sva")
}

fn solver(backend: Backend) -> Portfolio {
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    config.backends = vec![backend];
    Portfolio::new(config).unwrap()
}

fn system(loaded: &LoweredModel) -> TransitionSystem {
    let d = &loaded.design.design;
    let target = d.property(loaded.graph.contract().target.unwrap());
    let TemporalExprKind::Clocking { mut expression, .. } = d.temporal(target.expression).kind
    else {
        panic!("missing clock")
    };
    let mut requested = loaded.graph.state_expressions();
    if let TemporalExprKind::DisableIff {
        condition,
        expression: body,
    } = d.temporal(expression).kind
    {
        requested.push(condition);
        expression = body;
    }
    let TemporalExprKind::Unary {
        op: UnaryTemporalOp::SEventually,
        operand,
        ..
    } = d.temporal(expression).kind
    else {
        panic!("missing eventuality")
    };
    let TemporalExprKind::Simple {
        expression: goal, ..
    } = d.temporal(operand).kind
    else {
        panic!("missing goal")
    };
    requested.push(goal);
    let mut system = TransitionSystem::with_expressions(d, &requested).unwrap();
    system.schedule_clocks(d, &["clk".into()]).unwrap();
    system
}

#[test]
fn inactive_default_disable_reaches_assumptions_and_progress() {
    for condition in ["1'b0", "32'b0", "128'b0", "ZERO"] {
        let source = format!(
            r#"module dut(input bit clk, goal);
            localparam bit ZERO = 0;
            default clocking cb @(posedge clk); endclocking
            default disable iff ({condition});
            Live: assert property (s_eventually 1'b1);
            Premise: assume property (goal);
            Progress: assume property (s_nexttime 1'b1);
        endmodule"#
        );
        let loaded = load(&source, "dut").unwrap();
        assert_eq!(loaded.graph.contract().sampled.len(), 1);
        assert!(!loaded.graph.contract().temporal.is_empty());
    }
}

#[test]
fn explicit_inactive_disable_overrides_an_active_default() {
    let loaded = load(
        r#"module dut(input bit clk);
        default clocking cb @(posedge clk); endclocking
        default disable iff (1'b1);
        Live: assert property (disable iff (1'b0) s_eventually 1'b1);
        Progress: assume property (disable iff (1'b0) s_nexttime 1'b1);
    endmodule"#,
        "dut",
    )
    .unwrap();
    let d = &loaded.design.design;
    let body = d
        .property(loaded.graph.contract().target.unwrap())
        .expression;
    let TemporalExprKind::Clocking { expression, .. } = d.temporal(body).kind else {
        panic!("clock lost")
    };
    let TemporalExprKind::DisableIff { condition, .. } = d.temporal(expression).kind else {
        panic!("explicit disable lost")
    };
    let vigil::vir::ExprKind::Constant(value) = &d.expression(condition).kind else {
        panic!("disable is not a constant")
    };
    assert!(
        value
            .value
            .iter()
            .chain(&value.x_mask)
            .chain(&value.z_mask)
            .all(|v| *v == 0)
    );
}

#[test]
fn cancellable_or_unknown_progress_is_not_promoted_to_unconditional_progress() {
    for condition in ["cancel", "1'b1", "1'bx", "1'bz", "128'h10000000000000000"] {
        let source = format!(
            r#"module dut(input bit clk, cancel);
            default clocking cb @(posedge clk); endclocking
            default disable iff ({condition});
            Live: assert property (s_eventually 1'b1);
            Progress: assume property (s_nexttime 1'b1);
        endmodule"#
        );
        let loaded = load(&source, "dut").unwrap();
        let contract = loaded.graph.contract();
        assert_eq!(contract.temporal.len(), 1);
        assert!(contract.sampled.is_empty());
        let d = &loaded.design.design;
        let premise = d.property(contract.temporal[0]);
        let TemporalExprKind::Clocking { expression, .. } = d.temporal(premise.expression).kind
        else {
            panic!("clock lost")
        };
        assert!(matches!(
            d.temporal(expression).kind,
            TemporalExprKind::DisableIff { .. }
        ));
    }
}

fn hierarchy(progress: &str, goal: &str) -> String {
    format!(
        r#"module leaf(input bit clk, goal);
        default clocking cb @(posedge clk); endclocking
        Live: assert property (s_eventually {goal});
        Premise: assume property (!goal);
        {child_progress}
    endmodule
    module middle(input bit clk, goal); leaf u(clk, goal); endmodule
    module dut(input bit clk, goal);
        middle m(clk, goal);
        {top_progress}
    endmodule"#,
        child_progress = if progress == "child" {
            "Progress: assume property (s_nexttime 1'b1);"
        } else {
            ""
        },
        top_progress = if progress == "top" {
            "Progress: assume property (@(posedge clk) s_nexttime 1'b1);"
        } else {
            ""
        }
    )
}

#[test]
fn hierarchical_target_and_progress_share_the_top_clock_identity() {
    for progress in ["child", "top"] {
        let loaded = load(&hierarchy(progress, "1'b1"), "dut.m.u").unwrap();
        assert!(!loaded.graph.contract().temporal.is_empty());
    }
}

#[test]
fn hierarchical_sampled_assumptions_constrain_ticks_not_stuttering() {
    let loaded = load(&hierarchy("top", "1'b1"), "dut.m.u").unwrap();
    let d = &loaded.design.design;
    let mut system = system(&loaded);
    let allowed =
        vigil::environment::step_constraints(d, loaded.graph.contract(), &mut system).unwrap();
    let clock = system
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "clk")
        .unwrap()
        .clone();
    let goal = system
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "goal")
        .unwrap()
        .clone();
    let tick = vigil::symbolic::transition::event_condition(
        &mut system.formula,
        &clock.before,
        &clock.sampled,
        vigil::vir::EdgeKind::PosEdge,
    )
    .unwrap();
    let not_tick = system.formula.not(tick.clone());
    let violates = system.formula.is_true(goal.before);
    for backend in Backend::ALL {
        for (event, expected) in [
            (tick.clone(), Status::Unsat),
            (not_tick.clone(), Status::Sat),
        ] {
            assert_eq!(
                solver(backend)
                    .check(&Query::new(&[allowed.clone(), event, violates.clone()], &[]).unwrap())
                    .unwrap()
                    .status,
                expected
            );
        }
    }
}

#[test]
fn nontransparent_or_opposite_edge_clocks_do_not_supply_progress() {
    let opposite =
        hierarchy("top", "1'b1").replace("@(posedge clk) s_nexttime", "@(negedge clk) s_nexttime");
    let loaded = load(&opposite, "dut.m.u").unwrap();
    let d = &loaded.design.design;
    let premise = d.property(loaded.graph.contract().temporal[0]);
    let TemporalExprKind::Clocking { timing, .. } = d.temporal(premise.expression).kind else {
        panic!("clock lost")
    };
    assert!(matches!(
        d.timing(timing).kind,
        vigil::vir::TimingControlKind::SignalEvent {
            edge: vigil::vir::EdgeKind::NegEdge,
            ..
        }
    ));
    for actual in ["!clk", "bit'(clk)"] {
        let source = hierarchy("child", "1'b1")
            .replace("module dut(input bit clk", "module dut(input logic clk")
            .replace("middle m(clk, goal)", &format!("middle m({actual}, goal)"));
        let loaded = load(&source, "dut.m.u").unwrap();
        assert!(!loaded.graph.contract().temporal.is_empty());
    }
}
