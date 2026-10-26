use super::{ExprId, LValue, TimingId};

/// Assignment expression payload, shared by procedural and continuous contexts.
/// The enclosing Expr retains the resolved result type and source location.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssignmentExpr {
    pub target: LValue,
    pub value: ExprId,
    pub kind: AssignmentKind,
    pub op: Option<CompoundAssignmentOp>,
    /// Procedural intra-assignment timing, not the delay of a continuous driver.
    pub timing: Option<TimingId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssignmentKind {
    /// The ordinary `=` form; execution still depends on its enclosing context.
    Blocking,
    Nonblocking,
}

/// Compound assignments retain one lvalue evaluation; they are not duplicated reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompoundAssignmentOp {
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    BitAnd,
    BitOr,
    BitXor,
    LogicalShiftLeft,
    LogicalShiftRight,
    ArithmeticShiftLeft,
    ArithmeticShiftRight,
}
