use super::{ExprId, ScopeId, StatementId, TimingId, VariableId};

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
        condition: ExprId,
        then_branch: StatementId,
        else_branch: Option<StatementId>,
    },
    Case {
        subject: ExprId,
        items: Vec<CaseItem>,
        default: Option<StatementId>,
    },
    Assume(ExprId),
    Assert(ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseItem {
    pub matches: Vec<ExprId>,
    pub body: StatementId,
}
