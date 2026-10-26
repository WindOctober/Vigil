use super::{
    AssertionActionBlock, CaseCondition, ExprId, ImmediateAssertionKind, ImmediateAssertionTiming,
    PropertyKind, ScopeId, StatementId, TemporalId, TimingId, UniquePriorityCheck, VariableId,
};

/// Mirrors Slang's sequential and parallel block categories.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StatementBlockKind {
    Sequential,
    JoinAll,
    JoinAny,
    JoinNone,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Statement {
    Empty,
    Block {
        kind: StatementBlockKind,
        /// Present when the block introduces a lexical declaration scope.
        scope: Option<ScopeId>,
        statements: Vec<StatementId>,
    },
    VariableDecl(VariableId),
    /// Executes an expression, including ordinary/compound assignments and calls.
    Expression(ExprId),
    Return(Option<ExprId>),
    Timed {
        timing: TimingId,
        statement: StatementId,
    },
    Wait {
        condition: ExprId,
        statement: StatementId,
    },
    WaitFork,
    DisableFork,
    WaitOrder {
        events: Vec<ExprId>,
        pass: Option<StatementId>,
        fail: Option<StatementId>,
    },
    EventTrigger {
        target: ExprId,
        nonblocking: bool,
        timing: Option<TimingId>,
    },
    If {
        check: UniquePriorityCheck,
        condition: ExprId,
        then_branch: StatementId,
        else_branch: Option<StatementId>,
    },
    Case {
        condition: CaseCondition,
        check: UniquePriorityCheck,
        subject: ExprId,
        items: Vec<CaseItem>,
        default: Option<StatementId>,
    },
    ImmediateAssertion {
        kind: ImmediateAssertionKind,
        timing: ImmediateAssertionTiming,
        condition: ExprId,
        actions: AssertionActionBlock,
    },
    /// A procedural concurrent assertion at this control-flow position.
    /// It must not be hoisted into the design's static property collection.
    /// Attempt activation, value capture, and scheduling are not evaluated by VIR.
    ConcurrentAssertion {
        kind: PropertyKind,
        expression: TemporalId,
        actions: AssertionActionBlock,
    },
    /// Starts a property evaluation and blocks the enclosing process until completion.
    /// This is distinct from a static assertion item or an asynchronous attempt.
    Expect {
        expression: TemporalId,
        actions: AssertionActionBlock,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseItem {
    pub matches: Vec<ExprId>,
    pub body: StatementId,
}
