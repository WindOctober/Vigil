//! Inductive regions for local progress rules. Predicates select proof obligations,
//! never additional environment assumptions.
use crate::symbolic::formula::{BoolTerm, Formula};

pub struct Region {
    pub boundary: BoolTerm,
    /// Candidate invariant at the source only, until closure has been proved.
    pub step: BoolTerm,
    pub entry: BoolTerm,
    pub invariant_next: BoolTerm,
}

impl Region {
    // TODO: Design how agentic verification derives and certifies continuation
    // conditions from the fixed property, including any required auxiliary state.
    /// The caller supplies a checked rule's entry and continuation conditions.
    /// Establishment cannot assume the candidate invariant at either boundary.
    pub fn new(
        f: &mut Formula,
        boundary: BoolTerm,
        step: BoolTerm,
        entry: BoolTerm,
        continuation: BoolTerm,
        invariant: Option<(BoolTerm, BoolTerm)>,
    ) -> Self {
        let (before, after) = invariant.unwrap_or_else(|| (f.boolean(true), f.boolean(true)));
        let entry = f.and(step.clone(), entry);
        let step = f.and(step, continuation);
        Self {
            boundary: f.and(boundary, before.clone()),
            step: f.and(step, before),
            entry,
            invariant_next: after,
        }
    }

    /// Both queries must be UNSAT before the successor invariant can restrict a step.
    /// A SAT result is a certificate failure, not a concrete infinite counterexample.
    pub fn closure_violations(&self, f: &mut Formula) -> [BoolTerm; 2] {
        let outside = f.not(self.invariant_next.clone());
        [
            f.and(self.entry.clone(), outside.clone()),
            f.and(self.step.clone(), outside),
        ]
    }
}

/// Cancellation in the atomic settled-boundary model. Arguments are definite
/// truth predicates, so X/Z disable values do not cancel an attempt.
/// At a target event, post-update disable also permits an attempt after NBA reset
/// release. Between events, either disabled boundary cancels the attempt.
pub fn uncancelled(
    f: &mut Formula,
    event: BoolTerm,
    disabled_before: BoolTerm,
    disabled_after: BoolTerm,
) -> BoolTerm {
    let either = f.or(disabled_before, disabled_after.clone());
    let cancelled = f.ite(event, disabled_after, either);
    f.not(cancelled)
}
