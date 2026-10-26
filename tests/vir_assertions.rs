//! Structural assertion traversal; these tests do not evaluate assertion scheduling.
use vigil::vir::*;

fn bit() -> VirType {
    VirType::Integral {
        width: BitWidth::new(1).unwrap(),
        signed: false,
        four_state: true,
    }
}

fn signal(design: &mut Design, scope: ScopeId, name: &str) -> SignalId {
    design.add_signal(Signal {
        id: SignalId(0),
        scope,
        name: name.into(),
        ty: bit(),
        kind: SignalKind::State,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    })
}

fn assignment(design: &mut Design, target: SignalId, value: ExprId) -> ExprId {
    design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(target),
            value,
            kind: AssignmentKind::Blocking,
            op: None,
            timing: None,
        }),
        bit(),
    ))
}

fn writes(design: &Design, scope: ScopeId, body: StatementId) -> Vec<SignalId> {
    Process {
        id: ProcessId(0),
        scope,
        kind: ProcessKind::Initial,
        body,
        source: None,
    }
    .direct_writes(design)
}

#[test]
fn immediate_assertion_actions_are_traversed_without_deciding_which_branch_executes() {
    let mut design = Design::new("immediate_actions");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let condition_signal = signal(&mut design, scope, "condition");
    let pass_signal = signal(&mut design, scope, "pass");
    let fail_signal = signal(&mut design, scope, "fail");
    let condition = design.add_expr(Expr::new(ExprKind::Signal(condition_signal), bit()));
    let pass_expr = assignment(&mut design, pass_signal, condition);
    let fail_expr = assignment(&mut design, fail_signal, condition);
    let pass = design.add_statement(Statement::Expression(pass_expr));
    let fail = design.add_statement(Statement::Expression(fail_expr));
    let assertion = design.add_statement(Statement::ImmediateAssertion {
        kind: ImmediateAssertionKind::Assert,
        timing: ImmediateAssertionTiming::Simple,
        condition,
        actions: AssertionActionBlock {
            pass: Some(pass),
            fail: Some(fail),
        },
    });
    let guarded = design.add_statement(Statement::If {
        check: UniquePriorityCheck::None,
        condition,
        then_branch: assertion,
        else_branch: None,
    });
    assert_eq!(
        writes(&design, scope, guarded),
        vec![pass_signal, fail_signal]
    );
}

#[test]
fn procedural_assertion_actions_exclude_static_properties_and_declaration_initializers() {
    let mut design = Design::new("procedural_assertions");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let sampled = signal(&mut design, scope, "sampled");
    let pass_signal = signal(&mut design, scope, "pass");
    let fail_signal = signal(&mut design, scope, "fail");
    let static_signal = signal(&mut design, scope, "static_action");
    let init_signal = signal(&mut design, scope, "initializer_effect");
    let zero = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(1).unwrap()),
        false,
        true,
    ));
    let initializer = assignment(&mut design, init_signal, zero);
    design.set_signal_initializer(sampled, initializer);
    let condition = design.add_expr(Expr::new(ExprKind::Signal(sampled), bit()));
    let sequence = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::Simple {
            expression: condition,
            repetition: None,
        },
        category: TemporalCategory::Sequence,
        source: None,
    });
    let strong = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::StrongWeak {
            strength: Strength::Strong,
            sequence,
        },
        category: TemporalCategory::Property,
        source: None,
    });
    let clock = signal(&mut design, scope, "clock");
    let clock_expr = design.add_expr(Expr::new(ExprKind::Signal(clock), bit()));
    let timing = design.add_timing(TimingControl {
        kind: TimingControlKind::SignalEvent {
            edge: EdgeKind::PosEdge,
            expression: clock_expr,
            iff: None,
        },
        source: None,
    });
    let property = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::Clocking {
            timing,
            expression: strong,
        },
        category: TemporalCategory::Property,
        source: None,
    });
    let pass_expr = assignment(&mut design, pass_signal, condition);
    let fail_expr = assignment(&mut design, fail_signal, condition);
    let static_expr = assignment(&mut design, static_signal, condition);
    let pass = design.add_statement(Statement::Expression(pass_expr));
    let fail = design.add_statement(Statement::Expression(fail_expr));
    let static_action = design.add_statement(Statement::Expression(static_expr));
    design.add_property(Property {
        id: PropertyId(0),
        name: "static_check".into(),
        scope,
        kind: PropertyKind::Assert,
        expression: property,
        actions: AssertionActionBlock {
            pass: Some(static_action),
            fail: None,
        },
        source: None,
    });
    let actions = AssertionActionBlock {
        pass: Some(pass),
        fail: Some(fail),
    };
    for statement in [
        Statement::ConcurrentAssertion {
            kind: PropertyKind::Assert,
            expression: property,
            actions,
        },
        Statement::Expect {
            expression: property,
            actions,
        },
    ] {
        let body = design.add_statement(statement);
        assert_eq!(writes(&design, scope, body), vec![pass_signal, fail_signal]);
    }
}
