//! Local proof obligations for outstanding responses and persistence.
//! These predicates select checks; they never strengthen the RTL environment.
use crate::symbolic::formula::{BoolTerm, Formula};

/// All predicates refer to the same prepared global step. `completed` is an
/// actual sampled success, not an unsampled value at the destination boundary.
pub struct Response {
    pub event: BoolTerm,
    pub trigger: BoolTerm,
    pub completed: BoolTerm,
    pub uncancelled: BoolTerm,
}

pub struct WaitingDomain {
    pub waiting_domain: BoolTerm,
    /// Unfinished steps, before assuming the candidate successor invariant.
    pub continuing: BoolTerm,
    pub not_goal: BoolTerm,
    pub activation: BoolTerm,
    pub obligation_after: BoolTerm,
}

impl WaitingDomain {
    /// `boundary` is the admitted source-node domain; `step` includes the
    /// concrete relation and source premises. A candidate invariant is a pair
    /// of pre/post predicates. Its establishment and preservation must be
    /// proved with `closure_violations` before restricting successor states.
    pub fn response(
        f: &mut Formula,
        boundary: BoolTerm,
        step: BoolTerm,
        response: Response,
        invariant: Option<(BoolTerm, BoolTerm)>,
    ) -> Self {
        let (before, after) = invariant.unwrap_or_else(|| (f.boolean(true), f.boolean(true)));
        let not_goal = f.not(response.completed);
        let enabled = f.and(response.uncancelled, not_goal.clone());
        let unfinished = f.and(step, enabled);
        let trigger = f.and(response.event, response.trigger);
        // Establishment must not assume the proposed invariant at either end.
        let activation = f.and(unfinished.clone(), trigger);
        let waiting_domain = f.and(boundary, before.clone());
        // The trigger is intentionally absent: a pulse may disappear while
        // its response obligation remains outstanding.
        let continuing = f.and(unfinished, before);
        Self {
            waiting_domain,
            continuing,
            not_goal,
            activation,
            obligation_after: after,
        }
    }

    /// FG keeps the entire graph, including good-to-bad transitions. A good
    /// sample does not discharge persistence or permit replenishing the rank.
    /// `violating_sample` is event-gated by the property observer.
    pub fn persistence(
        f: &mut Formula,
        boundary: BoolTerm,
        step: BoolTerm,
        violating_sample: BoolTerm,
    ) -> Self {
        let activation = f.and(step.clone(), violating_sample.clone());
        Self {
            waiting_domain: boundary,
            continuing: step,
            not_goal: violating_sample,
            activation,
            obligation_after: f.boolean(true),
        }
    }

    /// SAT exposes a local certificate failure, not necessarily a reachable
    /// RTL counterexample. Both queries must be UNSAT to accept the invariant.
    pub fn closure_violations(&self, f: &mut Formula) -> [BoolTerm; 2] {
        let outside = f.not(self.obligation_after.clone());
        [
            f.and(self.activation.clone(), outside.clone()),
            f.and(self.continuing.clone(), outside),
        ]
    }
}

/// Cancellation in the atomic settled-boundary model. Arguments are definite
/// truth predicates (`is_true`), so X/Z disable values do not cancel a wait.
/// At a target event, post-update disable also permits a new attempt after an
/// NBA reset release. Between events, either disabled boundary cancels the wait.
/// This does not model transient pulses inside an atomic RTL update.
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
