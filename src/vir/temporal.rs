//! Assertion-expression structure modeled after Slang's `AssertionExpr.h`.
//! Operator variants preserve syntax distinctions, not an execution semantics.

use super::{ExprId, SourceSpan, TemporalId, TimingId, VariableId};
use std::fmt;

/// The semantic category established by the frontend, not inferred from spelling.
/// In particular, `and` and `or` can occur in either category.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TemporalCategory {
    Sequence,
    Property,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnaryTemporalOp {
    Not,
    NextTime,
    SNextTime,
    Always,
    SAlways,
    Eventually,
    SEventually,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryTemporalOp {
    And,
    Or,
    Intersect,
    Throughout,
    Within,
    Iff,
    Until,
    SUntil,
    UntilWith,
    SUntilWith,
    Implies,
    OverlappedImplication,
    NonOverlappedImplication,
    OverlappedFollowedBy,
    NonOverlappedFollowedBy,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Strength {
    Strong,
    Weak,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbortAction {
    Accept,
    Reject,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbortMode {
    Asynchronous,
    Synchronous,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RepetitionKind {
    Consecutive,
    GoTo,
    NonConsecutive,
}

/// Inclusive cycle or repetition bounds; `None` denotes `$`, not an omitted range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CycleRange {
    min: u32,
    max: Option<u32>,
}

impl CycleRange {
    pub fn new(min: u32, max: Option<u32>) -> Result<Self, RangeError> {
        if max.is_some_and(|value| value < min) {
            Err(RangeError)
        } else {
            Ok(Self { min, max })
        }
    }

    pub fn min(self) -> u32 {
        self.min
    }
    pub fn max(self) -> Option<u32> {
        self.max
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RangeError;

impl fmt::Display for RangeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("VIR cycle range maximum must not be below its minimum")
    }
}

impl std::error::Error for RangeError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SequenceRepetition {
    pub kind: RepetitionKind,
    pub range: CycleRange,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceElement {
    /// Delay before this element; the first element can also have a leading delay.
    pub delay: CycleRange,
    pub sequence: TemporalId,
    pub delay_source: Option<SourceSpan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalCaseItem {
    pub matches: Vec<ExprId>,
    pub body: TemporalId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalExprKind {
    Invalid,
    Simple {
        expression: ExprId,
        repetition: Option<SequenceRepetition>,
    },
    SequenceConcat(Vec<SequenceElement>),
    SequenceWithMatch {
        sequence: TemporalId,
        repetition: Option<SequenceRepetition>,
        match_items: Vec<ExprId>,
    },
    Unary {
        op: UnaryTemporalOp,
        operand: TemporalId,
        /// An absent range and an explicitly unbounded range remain distinct.
        range: Option<CycleRange>,
    },
    Binary {
        op: BinaryTemporalOp,
        left: TemporalId,
        right: TemporalId,
    },
    FirstMatch {
        sequence: TemporalId,
        match_items: Vec<ExprId>,
    },
    Clocking {
        timing: TimingId,
        expression: TemporalId,
    },
    StrongWeak {
        strength: Strength,
        sequence: TemporalId,
    },
    Abort {
        action: AbortAction,
        mode: AbortMode,
        condition: ExprId,
        expression: TemporalId,
    },
    Conditional {
        condition: ExprId,
        then_expr: TemporalId,
        else_expr: Option<TemporalId>,
    },
    Case {
        subject: ExprId,
        items: Vec<TemporalCaseItem>,
        default: Option<TemporalId>,
    },
    DisableIff {
        condition: ExprId,
        expression: TemporalId,
    },
    /// Lexical declaration scope of property-local variables from an assertion instance.
    LocalScope {
        locals: Vec<VariableId>,
        body: TemporalId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalExpr {
    pub kind: TemporalExprKind,
    pub category: TemporalCategory,
    pub source: Option<SourceSpan>,
}
