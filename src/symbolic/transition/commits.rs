//! Settled observations between nonblocking assignments, not extra clock steps.
use super::*;
use std::collections::HashMap;

/// One executed NBA: concatenated destinations become visible together.
#[derive(Clone, Eq, PartialEq)]
pub(super) struct Commit {
    pub writes: Vec<(SignalId, StorageWrite)>,
    pub guard: BoolTerm,
}

pub(super) fn merge(
    f: &mut Formula,
    yes_guard: &BoolTerm,
    no_guard: &BoolTerm,
    mut yes: Vec<Commit>,
    no: Vec<Commit>,
) -> Vec<Commit> {
    let common = yes.iter().zip(&no).take_while(|(a, b)| a == b).count();
    for entry in &mut yes[common..] {
        entry.guard = f.and(yes_guard.clone(), entry.guard.clone());
    }
    yes.extend(no.into_iter().skip(common).map(|mut entry| {
        entry.guard = f.and(no_guard.clone(), entry.guard);
        entry
    }));
    yes
}

/// Give the queues one shared total order per execution. Within a process,
/// nondecreasing keys and the source-position tie break preserve program order.
/// Across processes every interleaving has a strictly increasing numbering.
/// Keys are step-local choices, never RTL registers or certificate assumptions.
fn schedule(f: &mut Formula, queues: Vec<Vec<Commit>>) -> Vec<(Commit, Term)> {
    let count: usize = queues.iter().map(Vec::len).sum();
    let width = (usize::BITS - count.saturating_sub(1).leading_zeros()).max(1);
    let independent = queues.len() > 1;
    let mut ordered = Vec::with_capacity(count);
    for queue in queues {
        let mut previous = None;
        for commit in queue {
            let i = ordered.len();
            let key = if independent {
                let choice = f.input(format!("nba_order_{i}"), width);
                previous.map_or(choice.clone(), |prev: Term| {
                    let earlier = f.bv_compare("bvult", choice.clone(), prev.clone());
                    f.ite(earlier, prev, choice)
                })
            } else {
                f.bits(width, i as u64)
            };
            previous = Some(key.clone());
            ordered.push((commit, key));
        }
    }
    ordered
}

pub(super) fn pulses(
    f: &mut Formula,
    before: &BTreeMap<SignalId, Logic>,
    execution: &BTreeMap<ExprId, Logic>,
    cones: &BTreeMap<ExprId, BTreeSet<SignalId>>,
    queues: Vec<Vec<Commit>>,
) -> BTreeMap<ExprId, BoolTerm> {
    let order = schedule(f, queues);
    let mut result = BTreeMap::new();
    for (&expr, cone) in cones {
        let relevant: Vec<_> = order
            .iter()
            .enumerate()
            .filter(|(_, (c, _))| c.writes.iter().any(|(id, _)| cone.contains(id)))
            .collect();
        if relevant.len() < 2 {
            continue; // Pre-commit and Observed already cover both boundaries.
        }
        let condition = f.is_true(execution[&expr].clone());
        let mut hit = f.boolean(false);
        for &(cut, (_, end)) in &relevant {
            let mut words = BTreeMap::new();
            for &(i, (commit, key)) in &relevant {
                let included = if i == cut {
                    f.boolean(true)
                } else {
                    f.bv_compare(
                        if i < cut { "bvule" } else { "bvult" },
                        key.clone(),
                        end.clone(),
                    )
                };
                let enabled = f.and(included, commit.guard.clone());
                for (id, write) in &commit.writes {
                    if !cone.contains(id) {
                        continue;
                    }
                    // Distinct processes may own only disjoint bits. Within
                    // each process this traversal applies writes in RTL order.
                    let word = words.entry(*id).or_insert_with(|| before[id].clone());
                    let changed = write.apply(f, word.clone());
                    *word = f.logic_ite(enabled.clone(), changed, word.clone());
                }
            }
            // Evaluate the already lowered combinational condition in this cut.
            // Two-state storage has a constant zero special rail, not a symbol.
            let mut map = HashMap::new();
            for (id, value) in words {
                let old = &before[&id];
                map.insert(old.payload(), value.payload());
                if matches!(old.special.node(), crate::symbolic::formula::Node::Input(_)) {
                    map.insert(old.special(), value.special());
                }
            }
            let occurred = f
                .substitute(std::slice::from_ref(&condition), &map)
                .pop()
                .unwrap();
            hit = f.or(hit, occurred);
        }
        result.insert(expr, hit);
    }
    result
}
