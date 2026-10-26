//! Write-target traversal tests; these do not execute RTL.
use vigil::vir::{
    AssignmentExpr, AssignmentKind, BitWidth, Design, EdgeKind, Expr, ExprId, ExprKind, LValue,
    Process, ProcessId, ProcessKind, Signal, SignalId, SignalKind, SignalStorage, Statement,
    StatementBlockKind, StatementId, TimingControl, TimingControlKind, TimingId, VirType,
};

fn signal(design: &mut Design, name: &str) -> (SignalId, ExprId) {
    let id = design.add_signal(Signal {
        id: SignalId(0),
        scope: vigil::vir::ScopeId::ROOT,
        name: name.into(),
        ty: VirType::Integral {
            width: BitWidth::new(1).unwrap(),
            signed: false,
            four_state: true,
        },
        kind: SignalKind::Auxiliary,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    });
    let ty = design.signal(id).ty.clone();
    (id, design.add_expr(Expr::new(ExprKind::Signal(id), ty)))
}

fn timing(design: &mut Design, kind: TimingControlKind) -> TimingId {
    design.add_timing(TimingControl { kind, source: None })
}

fn process(kind: ProcessKind, body: StatementId) -> Process {
    Process {
        id: ProcessId(0),
        scope: vigil::vir::ScopeId::ROOT,
        kind,
        body,
        source: None,
    }
}

#[test]
fn write_collection_traverses_timed_statements_and_deduplicates_targets() {
    let mut design = Design::new("multiple_waits");
    let (_, clk_a) = signal(&mut design, "clk_a");
    let (_, clk_b) = signal(&mut design, "clk_b");
    let (q, value) = signal(&mut design, "q");
    let mut statements = Vec::new();
    for clock in [clk_a, clk_b] {
        let event = timing(
            &mut design,
            TimingControlKind::SignalEvent {
                edge: EdgeKind::PosEdge,
                expression: clock,
                iff: None,
            },
        );
        let update_expr = design.add_expr(Expr::new(
            ExprKind::Assignment(AssignmentExpr {
                target: LValue::Signal(q),
                value,
                kind: AssignmentKind::Blocking,
                timing: None,
                op: None,
            }),
            design.expression(value).ty.clone(),
        ));
        let update = design.add_statement(Statement::Expression(update_expr));
        statements.push(design.add_statement(Statement::Timed {
            timing: event,
            statement: update,
        }));
    }
    let body = design.add_statement(Statement::Block {
        scope: None,
        kind: StatementBlockKind::Sequential,
        statements,
    });
    let initial = process(ProcessKind::Initial, body);
    assert_eq!(initial.direct_writes(&design), vec![q]);
}

#[test]
fn write_collection_traverses_waits_branches_and_parallel_blocks() {
    let mut design = Design::new("waits");
    let (a, condition) = signal(&mut design, "a");
    let (b, other) = signal(&mut design, "b");
    let assign_a_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(a),
            value: other,
            kind: AssignmentKind::Blocking,
            timing: None,
            op: None,
        }),
        design.expression(other).ty.clone(),
    ));
    let assign_a = design.add_statement(Statement::Expression(assign_a_expr));
    let assign_b_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(b),
            value: condition,
            kind: AssignmentKind::Blocking,
            timing: None,
            op: None,
        }),
        design.expression(condition).ty.clone(),
    ));
    let assign_b = design.add_statement(Statement::Expression(assign_b_expr));
    let wait = design.add_statement(Statement::Wait {
        condition,
        statement: assign_a,
    });
    let order = design.add_statement(Statement::WaitOrder {
        events: vec![condition, other],
        pass: Some(wait),
        fail: Some(assign_b),
    });
    let trigger = design.add_statement(Statement::EventTrigger {
        target: condition,
        nonblocking: true,
        timing: None,
    });
    let wait_fork = design.add_statement(Statement::WaitFork);
    let disable = design.add_statement(Statement::DisableFork);
    for kind in [
        StatementBlockKind::Sequential,
        StatementBlockKind::JoinAll,
        StatementBlockKind::JoinAny,
        StatementBlockKind::JoinNone,
    ] {
        let body = design.add_statement(Statement::Block {
            scope: None,
            kind,
            statements: vec![order, trigger, wait_fork, disable],
        });
        assert_eq!(
            process(ProcessKind::Initial, body).direct_writes(&design),
            vec![a, b]
        );
    }
}
