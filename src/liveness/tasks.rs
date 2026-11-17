//! Proof tasks and the default exact CNF decomposition over GF/FG atoms.
//! Decomposition is a planning rule, not a proof. Consumers must separately
//! justify the compiled acceptance condition; this module selects no checker.
use super::acceptance::RabinTerm;
use super::normalize::{Formula, NormalizedProperty, Predicate};
use crate::solver::{Error, Result};

#[derive(Clone, Debug)]
pub struct Subtask {
    pub id: String,
    /// Original disjunctive clause, retained for explanation and equivalence tests.
    pub formula: Formula,
    /// None for prefix-sensitive or cancelled assertions, which retain their envelope.
    pub bad: Option<RabinTerm>,
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub subtasks: Vec<Subtask>,
}

impl Plan {
    pub fn cnf(property: &NormalizedProperty) -> Result<Self> {
        let subtasks = if property.disable.is_none() && acceptance_boolean(&property.formula) {
            cnf(&property.formula)
                .into_iter()
                .enumerate()
                .map(|(i, atoms)| {
                    let mut finite = Vec::new();
                    let mut recurrent = Vec::new();
                    for atom in &atoms {
                        match atom {
                            Formula::InfinitelyOften(p) => finite.push(p.clone()),
                            Formula::EventuallyAlways(p) => recurrent.push(p.negated()),
                            _ => unreachable!("CNF leaves are GF/FG atoms"),
                        }
                    }
                    Subtask {
                        id: format!("clause-{:03}", i + 1),
                        formula: if atoms.len() == 1 {
                            atoms.into_iter().next().unwrap()
                        } else {
                            Formula::Or(atoms)
                        },
                        bad: Some(RabinTerm {
                            fin: if finite.len() == 1 {
                                finite.remove(0)
                            } else {
                                Predicate::Or(finite)
                            },
                            inf: recurrent,
                        }),
                    }
                })
                .collect()
        } else {
            vec![Subtask {
                id: "whole".into(),
                formula: property.formula.clone(),
                bad: None,
            }]
        };
        Ok(Self { subtasks })
    }

    pub fn select(&self, binding: Option<&str>) -> Result<&Subtask> {
        match binding {
            Some(id) => self
                .subtasks
                .iter()
                .find(|task| task.id == id)
                .ok_or_else(|| Error(format!("unknown plan branch: {id}"))),
            None if self.subtasks.len() == 1 => Ok(&self.subtasks[0]),
            None => Err(Error(
                "multiple plan branches require an explicit selection".into(),
            )),
        }
    }
}

fn acceptance_boolean(f: &Formula) -> bool {
    match f {
        Formula::InfinitelyOften(_) | Formula::EventuallyAlways(_) => true,
        Formula::And(xs) | Formula::Or(xs) => !xs.is_empty() && xs.iter().all(acceptance_boolean),
        _ => false,
    }
}

// GF/FG predicates are indivisible atoms. Distribute only the outer Boolean
// structure; in particular, GF(p AND q) is never split into independent goals.
// TODO: Allow agent-proposed equivalent plans instead of eager CNF expansion.
fn cnf(f: &Formula) -> Vec<Vec<Formula>> {
    match f {
        Formula::InfinitelyOften(_) | Formula::EventuallyAlways(_) => vec![vec![f.clone()]],
        Formula::And(xs) => xs.iter().flat_map(cnf).collect(),
        Formula::Or(xs) => {
            let mut clauses = vec![Vec::new()];
            for x in xs {
                let next = cnf(x);
                clauses = clauses
                    .into_iter()
                    .flat_map(|prefix| {
                        next.iter().map(move |suffix| {
                            let mut clause = prefix.clone();
                            clause.extend(suffix.iter().cloned());
                            clause
                        })
                    })
                    .collect();
            }
            clauses
        }
        _ => unreachable!("acceptance_boolean checked the fragment"),
    }
}
