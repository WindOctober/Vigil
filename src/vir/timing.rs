//! Structural counterparts of Slang's `TimingControl` and `EdgeKind`.
//! Delay expressions retain their source-level units; they are not cycle counts.

use super::{ExprId, SourceSpan, TimingId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EdgeKind {
    /// No edge qualifier: an expression change or a named event occurrence.
    None,
    PosEdge,
    NegEdge,
    BothEdges,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BlockEventKind {
    Begin,
    End,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockEvent {
    pub target: ExprId,
    pub kind: BlockEventKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimingControlKind {
    /// Invalid source must remain distinguishable from an empty control.
    Invalid {
        child: Option<TimingId>,
    },
    Delay(ExprId),
    SignalEvent {
        edge: EdgeKind,
        expression: ExprId,
        iff: Option<ExprId>,
    },
    /// Any listed event can resume the waiting statement; this is not a sequence.
    EventList(Vec<TimingId>),
    /// `@*`; not interchangeable with the `always_comb` process kind.
    ImplicitEvent {
        /// Elaborated whole-signal sensitivity. `None` is unresolved, not empty.
        signals: Option<Vec<super::SignalId>>,
    },
    RepeatedEvent {
        count: ExprId,
        event: TimingId,
    },
    /// Rise, fall, and turn-off delays used by gates and nets.
    Delay3 {
        rise: ExprId,
        fall: Option<ExprId>,
        turn_off: Option<ExprId>,
    },
    OneStepDelay,
    CycleDelay(ExprId),
    /// Coverage block events; these are not ordinary signal edges.
    BlockEventList(Vec<BlockEvent>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimingControl {
    pub kind: TimingControlKind,
    pub source: Option<SourceSpan>,
}
