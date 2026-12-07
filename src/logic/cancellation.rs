//! Abort-aware source semantics (IEEE 1800-2023, 16.12). Cancellation is not an
//! environment assumption. Here true means absence of an assertion failure,
//! including a disabled attempt; it does not report an assertion pass or cover.
use super::ltl::{Binary as B, Ltl, Unary as U};
use crate::symbolic::auxiliary::Auxiliary;
use crate::symbolic::formula::{BoolTerm, Formula, Term};
use crate::vir::ExprId;
use std::collections::{BTreeMap, HashMap};

/// Host-owned observations, distinct from ordinary preponed expression APs.
#[derive(Clone, Debug)]
pub struct Cancellation {
    pub condition: ExprId,
    pub disabled: String,
    /// Absent for single-sample properties, which have no pending evaluation.
    pub interrupted: Option<String>,
}

/// Supplied by the execution adapter, never by a certificate. `occurred` covers
/// every cancellation event since the previous execution observation, including
/// a pulse that has ended before the current sample. `disabled` is the unsampled
/// value at assertion evaluation, not a preponed or prospective sampled value.
/// Both terms denote definite truth: X/Z alone do not activate cancellation.
pub struct CancellationEvent {
    pub disabled: BoolTerm,
    pub occurred: BoolTerm,
}

impl CancellationEvent {
    /// An older attempt also sees a pulse that ended at NBA commit. A new
    /// attempt reads only the final unsampled level in Observed.
    pub(crate) fn at_step(
        sys: &mut crate::symbolic::transition::TransitionSystem,
        condition: ExprId,
    ) -> Self {
        let before_commit = sys.formula.is_true(sys.expressions[&condition].clone());
        let disabled = sys
            .formula
            .is_true(sys.post_expressions[&condition].clone());
        let mut occurred = sys.formula.or(before_commit, disabled.clone());
        if let Some(pulse) = sys.commit_pulses.get(&condition) {
            occurred = sys.formula.or(occurred, pulse.clone());
        }
        Self { occurred, disabled }
    }
}

pub struct Observations {
    pub atoms: BTreeMap<String, BoolTerm>,
    /// Stored prefix of each `_since` event, before incorporating this step.
    /// Keys are logical names; the values are read-only product boundaries.
    pub histories: BTreeMap<String, (BoolTerm, BoolTerm)>,
    /// One boundary pair per physical cell, for concrete witness stitching.
    pub(crate) cells: Vec<(BoolTerm, BoolTerm)>,
    pub initial: BoolTerm,
    pub relation: BoolTerm,
    pub updates: HashMap<Term, Term>,
}

/// Accumulate cancellation between samples. Clear the accumulator AFTER exposing
/// it at a sample; do not reset the agent's independently defined past histories.
pub(super) fn observe(
    bindings: &[Cancellation],
    f: &mut Formula,
    sample: BoolTerm,
    events: &BTreeMap<ExprId, CancellationEvent>,
    mut atoms: BTreeMap<String, BoolTerm>,
) -> Result<Observations, String> {
    let mut auxiliary = Auxiliary::new(f);
    let mut histories = BTreeMap::new();
    let mut cells = Vec::new();
    let mut symbols = Formula::default();
    // Local to one sample domain. Every accumulator starts false and clears
    // after that same sample, so identical step-event terms imply identical
    // recurrences. No source-name matching or trace-equivalence heuristic.
    let mut by_event = HashMap::new();
    for binding in bindings {
        let event = events
            .get(&binding.condition)
            .ok_or("missing cancellation event binding")?;
        atoms.insert(binding.disabled.clone(), event.disabled.clone());
        let Some(name) = &binding.interrupted else {
            continue;
        };
        let occurred = f.or(event.occurred.clone(), event.disabled.clone());
        let (cell, interrupted) = by_event
            .entry(occurred.clone())
            .or_insert_with(|| {
                let before = symbols.bool_input(format!("vigil_{name}_pre"));
                let after = symbols.bool_input(format!("vigil_{name}_post"));
                let interrupted = f.or(before.clone(), occurred);
                let clear = f.boolean(false);
                let update = f.ite(sample.clone(), clear.clone(), interrupted.clone());
                auxiliary.define(f, before.clone(), after.clone(), update, Some(clear));
                let cell = (before, after);
                cells.push(cell.clone());
                (cell, interrupted)
            })
            .clone();
        histories.insert(name.clone(), cell);
        atoms.insert(name.clone(), interrupted);
    }
    Ok(Observations {
        atoms,
        histories,
        cells,
        initial: auxiliary.initial,
        relation: auxiliary.relation,
        updates: auxiliary.updates,
    })
}

/// Compile one attempt, before the outer G that starts an attempt per sample.
/// A prior gap can cancel an old attempt, never a newly started one. Subsequent
/// samples use `interrupted`, which also includes their current disable value.
/// Retain the source temporal tree: infinite-word simplification before this
/// pass can erase finite failure timing (e.g. F p & G !p is not an immediate fail).
pub(super) fn compile(body: &Ltl, binding: &Cancellation) -> Result<Ltl, String> {
    let continuation = binding
        .interrupted
        .clone()
        .map(Ltl::Atom)
        .unwrap_or(Ltl::Constant(false));
    Ok(or(
        Ltl::Atom(binding.disabled.clone()),
        active(body, &continuation)?,
    ))
}

fn or(a: Ltl, b: Ltl) -> Ltl {
    Ltl::binary(B::Or, a, b)
}
fn and(a: Ltl, b: Ltl) -> Ltl {
    Ltl::binary(B::And, a, b)
}
fn next(a: Ltl) -> Ltl {
    Ltl::unary(U::Next, a)
}

/// Positive temporal operators obey their one-step recurrences until cancellation.
/// State negation is safe. Negated temporal properties require separate finite
/// completion semantics and are deliberately rejected, not normalized away.
fn active(body: &Ltl, cancel: &Ltl) -> Result<Ltl, String> {
    if body.is_state() {
        return Ok(body.clone());
    }
    Ok(match body {
        Ltl::Sequence(s) => {
            let mut s = s.clone();
            s.interrupt = Some(cancel.clone());
            if let super::sequence::Binding::Suffix(tail) = &mut s.binding {
                *tail = active(tail, cancel)?;
            }
            Ltl::Sequence(s)
        }
        Ltl::Unary(U::Next, x) => next(or(cancel.clone(), active(x, cancel)?)),
        Ltl::Unary(U::Eventually, x) => {
            let x = active(x, cancel)?;
            or(x.clone(), next(Ltl::unary(U::Eventually, or(cancel.clone(), x))))
        }
        Ltl::Unary(U::Always, x) => {
            let x = active(x, cancel)?;
            // x W cancel = cancel R (cancel | x).
            let rest = Ltl::binary(B::Release, cancel.clone(), or(cancel.clone(), x.clone()));
            and(x, next(rest))
        }
        Ltl::Binary(op @ (B::And | B::Or), a, b) =>
            Ltl::binary(*op, active(a, cancel)?, active(b, cancel)?),
        Ltl::Binary(B::Until, a, b) => {
            let a = active(a, cancel)?;
            let b = active(b, cancel)?;
            let rest = Ltl::binary(B::Until, a.clone(), or(cancel.clone(), b.clone()));
            or(b, and(a, next(rest)))
        }
        _ => return Err("disable iff currently requires positive future operators and state-only negation/antecedents".into()),
    })
}
