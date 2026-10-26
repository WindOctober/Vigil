//! Tests for VIR construction helpers and write-target traversal.
use vigil::vir::{
    AssignmentExpr, AssignmentKind, BinaryOp, BitVector, BitWidth, CycleRange, Design, EdgeKind,
    Expr, ExprKind, LValue, Process, ProcessId, ProcessKind, Signal, SignalId, SignalKind,
    SignalStorage, Statement, TimingControl, TimingControlKind, VirType,
};

#[test]
fn vir_represents_a_clocked_state_update() {
    let width = BitWidth::new(8).unwrap();
    let mut design = Design::new("lfsr");
    let clock_signal = design.add_signal(Signal {
        id: SignalId(0),
        scope: vigil::vir::ScopeId::ROOT,
        name: "clk".to_owned(),
        ty: VirType::Integral {
            width: BitWidth::new(1).unwrap(),
            signed: false,
            four_state: false,
        },
        kind: SignalKind::Input,
        storage: SignalStorage::Net(vigil::vir::NetKind::Wire),
        source: None,
    });
    let state = design.add_signal(Signal {
        id: SignalId(0),
        scope: vigil::vir::ScopeId::ROOT,
        name: "lfsr_q".to_owned(),
        ty: VirType::Integral {
            width,
            signed: false,
            four_state: true,
        },
        kind: SignalKind::State,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    });
    let clock_expr = design.add_expr(Expr::new(
        ExprKind::Signal(clock_signal),
        design.signal(clock_signal).ty.clone(),
    ));
    let clock = design.add_timing(TimingControl {
        kind: TimingControlKind::SignalEvent {
            edge: EdgeKind::PosEdge,
            expression: clock_expr,
            iff: None,
        },
        source: None,
    });
    let state_type = design.signal(state).ty.clone();
    let current = design.add_expr(Expr::new(ExprKind::Signal(state), state_type.clone()));
    let zero = design.add_expr(Expr::constant(BitVector::zero(width), false, true));
    let next = design.add_expr(Expr::new(
        ExprKind::Binary {
            op: BinaryOp::BitXor,
            left: current,
            right: zero,
        },
        state_type,
    ));
    let update_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(state),
            value: next,
            kind: AssignmentKind::Nonblocking,
            timing: None,
            op: None,
        }),
        design.expression(next).ty.clone(),
    ));
    let update = design.add_statement(Statement::Expression(update_expr));
    let body = design.add_statement(Statement::Timed {
        timing: clock,
        statement: update,
    });
    let process = design.add_process(Process {
        id: ProcessId(0),
        scope: vigil::vir::ScopeId::ROOT,
        kind: ProcessKind::AlwaysFF,
        body,
        source: None,
    });
    assert_eq!(design.process(process).direct_writes(&design), vec![state]);
}

#[test]
fn vir_rejects_invalid_width_and_range() {
    assert!(BitWidth::new(0).is_err());
    assert!(CycleRange::new(4, Some(2)).is_err());
    assert!(BitWidth::new(1).is_ok());
    assert!(BitWidth::new(u32::MAX).is_ok());
    assert!(CycleRange::new(0, Some(0)).is_ok());
    assert!(CycleRange::new(2, Some(2)).is_ok());
    assert!(CycleRange::new(2, Some(3)).is_ok());
    assert!(CycleRange::new(2, None).is_ok());
}
