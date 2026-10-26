use super::{ContinuousAssignId, ExprId, LValue, ScopeId, SourceSpan, TimingId};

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DriveStrength {
    Supply,
    Strong,
    Pull,
    Weak,
    HighZ,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DriveStrengthPair {
    pub zero: DriveStrength,
    pub one: DriveStrength,
}

/// Module-level continuous driver, analogous to Slang's ContinuousAssignSymbol.
/// Not a Statement: it has neither a procedural position nor a blocking/NBA kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContinuousAssign {
    pub id: ContinuousAssignId,
    pub scope: ScopeId,
    /// References ExprKind::Assignment, not a procedural statement.
    pub assignment: ExprId,
    /// Driver delay, distinct from a procedural intra-assignment timing control.
    pub delay: Option<TimingId>,
    /// None preserves an omitted strength specification.
    pub strength: Option<DriveStrengthPair>,
    pub source: Option<SourceSpan>,
}
