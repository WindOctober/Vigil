use super::{
    AssertionActionBlock, CaseCondition, ExprId, ImmediateAssertionKind, ImmediateAssertionTiming,
    ScopeId, StatementId, TemporalId, TimingId, UniquePriorityCheck, VariableId,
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
    For {
        initializers: Vec<ExprId>,
        condition: Option<ExprId>,
        steps: Vec<ExprId>,
        body: StatementId,
    },
    /// Executes an expression, including ordinary/compound assignments and calls.
    Expression(ExprId),
    Break,
    Continue,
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
    /// Start an attempt of this directive at this control-flow position.
    ConcurrentAssertion(super::PropertyId),
    /// Starts a property evaluation and blocks the enclosing process until completion.
    /// This is distinct from a static assertion item or an asynchronous attempt.
    Expect {
        expression: TemporalId,
        actions: AssertionActionBlock,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseItem {
    pub matches: Vec<super::InsideItem>,
    pub body: StatementId,
}
