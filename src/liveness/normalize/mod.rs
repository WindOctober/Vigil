//! Infinite-sampled-trace normalization, separate from progress certification.
//!
//! Concurrent assertions start at every sampling event (an implicit outer G).
//! Clocking and cancellation remain outside the formula: the rewrites describe
//! uninterrupted attempts, not a replacement of `disable iff` by an assumption.
// TODO: Support agent-proposed alternatives to the host-owned task decomposition.
// Check equivalence under the fixed clock, cancellation and environment contract
// before accepting a different AND/OR proof structure.
mod finite;
mod rewrite;

use crate::solver::{Error, Result};
use crate::vir::*;

/// A finite-lookahead predicate. Source leaves retain their SVA category, bounds,
/// strength and source location in VIR; no sequence is reduced to its first item.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Predicate {
    /// `negated` complements property satisfaction, not the four-state SV value.
    Source {
        expression: TemporalId,
        negated: bool,
    },
    And(Vec<Predicate>),
    Or(Vec<Predicate>),
    /// A generated shift, measured in events of the enclosing sampling clock.
    Next {
        cycles: u32,
        operand: Box<Predicate>,
    },
}

/// Positive Boolean combinations of GF/FG are the acceptance fragment.
/// Residual F/G/X retain prefix-sensitive obligations rather than approximating
/// response properties by fairness. No CNF/DNF expansion is performed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Formula {
    Finite(Predicate),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    InfinitelyOften(Predicate),
    EventuallyAlways(Predicate),
    Eventually(Box<Formula>),
    Always(Box<Formula>),
    Next { cycles: u32, operand: Box<Formula> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NormalizedProperty {
    pub property: PropertyId,
    pub timing: TimingId,
    pub disable: Option<ExprId>,
    /// Original per-attempt body, needed by cancellation/obligation consumers.
    pub body: TemporalId,
    /// Includes the concurrent assertion's implicit outer G.
    pub formula: Formula,
}

/// Normalize a static concurrent assertion on an infinite sampling trace.
/// Successful normalization is not a proof, nor a claim of backend support.
pub fn normalize(design: &Design, property: PropertyId) -> Result<NormalizedProperty> {
    let declaration = design.property(property);
    if declaration.kind != PropertyKind::Assert {
        return Err(Error("liveness target must be an RTL assertion".into()));
    }
    let TemporalExprKind::Clocking { timing, expression } =
        design.temporal(declaration.expression).kind
    else {
        return Err(Error(
            "liveness normalization requires an outer sampling clock".into(),
        ));
    };
    let (disable, body) = match design.temporal(expression).kind {
        TemporalExprKind::DisableIff {
            condition,
            expression,
        } => (Some(condition), expression),
        _ => (None, expression),
    };
    Ok(NormalizedProperty {
        property,
        timing,
        disable,
        body,
        formula: Formula::always(convert(design, body)?),
    })
}

fn convert(design: &Design, id: TemporalId) -> Result<Formula> {
    use BinaryTemporalOp as B;
    use UnaryTemporalOp as U;
    let node = design.temporal(id);
    let formula = match &node.kind {
        TemporalExprKind::Unary {
            op: U::Not,
            operand,
            range: None,
        } => convert(design, *operand)?.negated(),
        TemporalExprKind::Binary { op, left, right }
            if node.category == TemporalCategory::Property
                && matches!(op, B::And | B::Or | B::Implies | B::Iff) =>
        {
            let left = convert(design, *left)?;
            let right = convert(design, *right)?;
            match op {
                B::And => Formula::and(vec![left, right]),
                B::Or => Formula::or(vec![left, right]),
                B::Implies => Formula::or(vec![left.negated(), right]),
                B::Iff => Formula::and(vec![
                    Formula::or(vec![left.negated(), right.clone()]),
                    Formula::or(vec![right.negated(), left]),
                ]),
                _ => unreachable!(),
            }
        }
        TemporalExprKind::Binary {
            op: op @ (B::OverlappedImplication | B::NonOverlappedImplication),
            left,
            right,
        } if matches!(
            design.temporal(*left).kind,
            TemporalExprKind::Simple {
                repetition: None,
                ..
            }
        ) =>
        {
            let antecedent = convert(design, *left)?;
            let consequent = convert(design, *right)?;
            let consequent = if *op == B::NonOverlappedImplication {
                Formula::next(1, consequent)
            } else {
                consequent
            };
            Formula::or(vec![antecedent.negated(), consequent])
        }
        TemporalExprKind::Unary {
            op: U::NextTime | U::SNextTime,
            operand,
            range,
        } => {
            let cycles = match range {
                None => 1,
                Some(range) if range.max() == Some(range.min()) => range.min(),
                _ => return Err(unsupported(id, "nexttime requires a finite exact offset")),
            };
            Formula::next(cycles, convert(design, *operand)?)
        }
        TemporalExprKind::Unary {
            op: op @ (U::Always | U::SEventually),
            operand,
            range,
        } if range.is_none_or(|r| r.max().is_none()) => {
            let inner = convert(design, *operand)?;
            let inner = if *op == U::Always {
                Formula::always(inner)
            } else {
                Formula::eventually(inner)
            };
            Formula::next(range.map_or(0, |r| r.min()), inner)
        }
        _ if finite::is_finite(design, id) => Formula::Finite(Predicate::Source {
            expression: id,
            negated: false,
        }),
        _ => {
            return Err(unsupported(
                id,
                "requires a temporal monitor (unbounded sequence/until, sequence antecedent, or nested clock/cancellation)",
            ));
        }
    };
    Ok(formula)
}

fn unsupported(id: TemporalId, reason: &str) -> Error {
    Error(format!(
        "unsupported liveness normalization at temporal {}: {reason}",
        id.0
    ))
}
