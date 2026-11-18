//! Exact CNF planning for Boolean combinations of GF/FG state predicates.
//! Clause negations remain GF/FG formulas on the same run.
use super::ltl::{Binary as B, Ltl, Unary as U};

#[derive(Clone, Debug)]
pub struct Clause {
    pub name: String,
    pub formula: Ltl,
}

impl Clause {
    pub fn negated(&self) -> Result<Ltl, String> {
        nnf(&self.formula, true)
    }
}

pub fn plan(formula: &Ltl) -> Result<Vec<Clause>, String> {
    let nnf = nnf(formula, false)?;
    Ok(cnf(&nnf)
        .into_iter()
        .enumerate()
        .map(|(i, atoms)| Clause {
            name: format!("clause-{:03}", i + 1),
            formula: atoms
                .into_iter()
                .reduce(|a, b| Ltl::binary(B::Or, a, b))
                .unwrap_or(Ltl::Constant(false)),
        })
        .collect())
}

fn nnf(f: &Ltl, negative: bool) -> Result<Ltl, String> {
    Ok(match f {
        Ltl::Constant(x) => Ltl::Constant(*x ^ negative),
        Ltl::Unary(U::Not, x) => nnf(x, !negative)?,
        Ltl::Binary(op @ (B::And | B::Or), a, b) => {
            let op = if negative {
                if *op == B::And { B::Or } else { B::And }
            } else {
                *op
            };
            Ltl::binary(op, nnf(a, negative)?, nnf(b, negative)?)
        }
        Ltl::Unary(outer @ (U::Always | U::Eventually), inner) => {
            let inner_op = if *outer == U::Always {
                U::Eventually
            } else {
                U::Always
            };
            let Ltl::Unary(op, predicate) = inner.as_ref() else {
                return Err("reduction requires GF/FG of state predicates".into());
            };
            if *op != inner_op || !predicate.is_state() {
                return Err("reduction requires GF/FG of state predicates".into());
            }
            let (outer, inner) = if negative {
                (inner_op, *outer)
            } else {
                (*outer, inner_op)
            };
            let p = if negative {
                predicate.clone().negated()
            } else {
                *predicate.clone()
            };
            Ltl::unary(outer, Ltl::unary(inner, p))
        }
        _ => {
            return Err("reduction must be a Boolean combination of GF/FG state predicates".into());
        }
    })
}

fn cnf(f: &Ltl) -> Vec<Vec<Ltl>> {
    match f {
        Ltl::Binary(B::And, a, b) => cnf(a).into_iter().chain(cnf(b)).collect(),
        Ltl::Binary(B::Or, a, b) => {
            let rhs = cnf(b);
            cnf(a)
                .into_iter()
                .flat_map(|prefix| {
                    rhs.iter()
                        .map(move |suffix| prefix.iter().chain(suffix).cloned().collect())
                })
                .collect()
        }
        _ => vec![vec![f.clone()]],
    }
}
