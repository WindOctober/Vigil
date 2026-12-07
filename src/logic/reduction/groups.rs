//! Check equivalence as two families of conjunct implications. A smaller
//! antecedent can prove an implication, but cannot refute the full one.
use super::premises::{condition, conjunction};
use super::*;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Groups {
    pub target: Option<Vec<Group>>,
    pub assumptions: Option<Vec<Group>>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Group {
    pub source: Vec<usize>,
    pub reduced: Vec<usize>,
}

fn partition(clauses: &[&Ltl], ids: &[usize], used: &mut [bool]) -> Result<Ltl, String> {
    let mut selected = Vec::new();
    for id in ids {
        let i = id
            .checked_sub(1)
            .filter(|&i| i < clauses.len())
            .ok_or_else(|| format!("conjunct {id} outside 1..={}", clauses.len()))?;
        if std::mem::replace(&mut used[i], true) {
            return Err(format!("repeated conjunct {id}"));
        }
        selected.push(clauses[i].clone());
    }
    Ok(conjunction(&selected))
}

pub(super) fn check(
    label: &str,
    source: &Ltl,
    reduced: &Ltl,
    histories: &[History],
    groups: Option<&[Group]>,
    checker: &dyn TemporalChecker,
) -> Result<(), String> {
    if !source.is_future() || !reduced.is_future() {
        return Err(format!(
            "{label}: equivalence requires future-only formulas"
        ));
    }
    let Some(groups) = groups else {
        return equivalent(label, source, reduced, histories, checker);
    };
    let (a, b) = (source_conjuncts(source), source_conjuncts(reduced));
    let (mut used_a, mut used_b) = (vec![false; a.len()], vec![false; b.len()]);
    let mut pairs = Vec::new();
    for (i, group) in groups.iter().enumerate() {
        let tag = format!("{label} group {}", i + 1);
        if group.source.is_empty() && group.reduced.is_empty() {
            return Err(format!("{tag}: empty group"));
        }
        let a =
            partition(&a, &group.source, &mut used_a).map_err(|e| format!("{tag} source: {e}"))?;
        let b = partition(&b, &group.reduced, &mut used_b)
            .map_err(|e| format!("{tag} reduced: {e}"))?;
        pairs.push((tag, a, b));
    }
    if used_a.contains(&false) || used_b.contains(&false) {
        return Err(format!(
            "{label}: groups must cover every source and reduced conjunct"
        ));
    }
    for (tag, a, b) in pairs {
        equivalent(&tag, &a, &b, histories, checker)?;
    }
    Ok(())
}

fn globally(p: &Ltl, out: &mut Vec<Ltl>) {
    out.extend(
        source_conjuncts(p)
            .into_iter()
            .map(|p| Ltl::unary(U::Always, p.clone())),
    );
}

/// On an infinite word, an initially true literal with `good' = good & c`
/// satisfies `GF good = FG good = G c`. In `GF(good & event)` this lets us
/// separate `G c` without separating the ordinary simultaneous event factors.
/// These are checking views only: RTL still receives the submitted monitor.
fn obligations(f: &Ltl, histories: &[History]) -> Vec<Ltl> {
    let mut out = Vec::new();
    for term in source_conjuncts(f) {
        let recurrence = match term {
            Ltl::Unary(U::Always, x) => match x.as_ref() {
                Ltl::Unary(U::Eventually, p) => Some((true, p)),
                _ => {
                    globally(x, &mut out);
                    continue;
                }
            },
            Ltl::Unary(U::Eventually, x) => match x.as_ref() {
                Ltl::Unary(U::Always, p) => Some((false, p)),
                _ => None,
            },
            _ => None,
        };
        let Some((gf, pred)) = recurrence else {
            out.push(term.clone());
            continue;
        };
        let mut ordinary = Vec::new();
        for factor in source_conjuncts(pred) {
            if let Some(c) = histories.iter().find_map(|h| condition(h, factor)) {
                globally(&c, &mut out);
            } else if gf {
                ordinary.push(factor.clone());
            } else {
                // FG, unlike GF, distributes over finite conjunctions.
                out.push(Ltl::unary(
                    U::Eventually,
                    Ltl::unary(U::Always, factor.clone()),
                ));
            }
        }
        if !ordinary.is_empty() {
            out.push(Ltl::unary(
                U::Always,
                Ltl::unary(U::Eventually, conjunction(&ordinary)),
            ));
        }
    }
    out
}

struct Part {
    formula: Ltl,
    support: BTreeSet<String>,
}

fn equivalent(
    label: &str,
    source: &Ltl,
    reduced: &Ltl,
    histories: &[History],
    checker: &dyn TemporalChecker,
) -> Result<(), String> {
    let cell_names: BTreeSet<_> = histories.iter().map(|h| h.name.as_str()).collect();
    let parts = |f| {
        obligations(f, histories)
            .into_iter()
            .map(|formula| Part {
                support: dependencies(histories, &formula)
                    .into_iter()
                    .filter(|name| !cell_names.contains(name.as_str()))
                    .collect(),
                formula,
            })
            .collect::<Vec<_>>()
    };
    let (a, b) = (parts(source), parts(reduced));
    for (direction, from, to) in [("source => reduced", &a, &b), ("reduced => source", &b, &a)] {
        for (i, goal) in to.iter().enumerate() {
            if from.iter().any(|p| p.formula == goal.formula) {
                continue;
            }
            let query = |parts: &[&Part]| {
                let premise =
                    conjunction(&parts.iter().map(|p| p.formula.clone()).collect::<Vec<_>>());
                checker.check_implication(histories, &premise, &goal.formula)
            };
            let related: Vec<_> = from
                .iter()
                .filter(|p| p.support == goal.support || !goal.support.is_disjoint(&p.support))
                .collect();
            // A common reset AP need not pull every other clause into an
            // otherwise one-to-one check; equality of supports is only a hint.
            let aligned: Vec<_> = related
                .iter()
                .copied()
                .filter(|p| p.support == goal.support)
                .collect();
            if !aligned.is_empty()
                && aligned.len() < related.len()
                && query(&aligned)? == Status::Unsat
            {
                continue;
            }
            let mut status = query(&related)?;
            if status != Status::Unsat && related.len() < from.len() {
                // E.g. disjoint contradictory assumptions can make an otherwise
                // satisfiable local counterexample impossible. Restore context.
                status = query(&from.iter().collect::<Vec<_>>())?;
            }
            if status != Status::Unsat {
                return Err(format!(
                    "{label}: logical equivalence not established ({status:?}); {direction}, obligation {}: {}",
                    i + 1,
                    goal.formula
                ));
            }
        }
    }
    Ok(())
}
