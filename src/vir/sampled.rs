//! Structural representations of common sampled-value system functions.
//! Slang models these as calls; VIR makes their temporal arguments explicit.

use super::{ExprId, TimingId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueChangeKind {
    Rose,
    Fell,
    Stable,
    Changed,
}

/// The sampling event after clock resolution, regardless of source spelling.
/// Unresolved clocks are frontend errors and cannot be represented here.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SamplingClock {
    Resolved(TimingId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SampledValueExpr {
    /// `$sampled(value)` has no optional clock argument.
    Sampled { value: ExprId },
    ValueChange {
        kind: ValueChangeKind,
        value: ExprId,
        clock: SamplingClock,
    },
    Past {
        value: ExprId,
        /// `None` preserves the omitted argument (default: one sampled tick).
        /// An explicit argument must be a positive constant, checked by Slang.
        ticks: Option<ExprId>,
        /// Gating expression for sampled ticks, not an assertion disable condition.
        gate: Option<ExprId>,
        clock: SamplingClock,
    },
}
