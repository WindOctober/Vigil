//! Exact dead-definition elimination on a finite, existential query. Work on
//! positive conjuncts only: an equation under OR, NOT or a binder is not an
//! unconditional RTL update. A requested model term is a use, just like a guard.
use super::{BoolTerm, Error, Node, Result, Sort, Term};
use std::collections::{HashMap, HashSet};

fn conjuncts(roots: &[BoolTerm]) -> Vec<&Term> {
    let mut pending: Vec<_> = roots.iter().rev().map(AsRef::as_ref).collect();
    let mut seen = HashSet::new();
    let mut leaves = Vec::new();
    while let Some(t) = pending.pop() {
        if seen.insert(t) {
            match t.node() {
                Node::App(op, args)
                    if op == "and"
                        && args.len() == 2
                        && args.iter().all(|a| a.sort() == Sort::Bool) =>
                {
                    pending.extend(args.iter().rev())
                }
                _ => leaves.push(t),
            }
        }
    }
    leaves
}

fn equation(t: &Term) -> Option<&[Term]> {
    match t.node() {
        Node::App(op, args)
            if op == "="
                && args.len() == 2
                && args[0].sort() == args[1].sort()
                && args.iter().any(|a| matches!(a.node(), Node::Input(_))) =>
        {
            Some(args)
        }
        _ => None,
    }
}

// With the other inputs fixed, a composition of writes to an independent
// array or to x itself has a fixed point: applying it twice changes nothing.
fn base_only(x: &Term, rhs: &Term) -> bool {
    #[derive(PartialEq, Copy, Clone)]
    enum Use {
        None,
        Base,
        Other,
    }
    let mut usage = HashMap::new();
    for t in crate::symbolic::formula::reachable(std::slice::from_ref(rhs)) {
        let kind = match t.node() {
            _ if t == x => Use::Base,
            Node::App(op, a) if a.iter().any(|v| usage[v] != Use::None) => {
                match (op.as_str(), a.as_slice()) {
                    ("store", [b, k, v])
                        if usage[b] != Use::Other
                            && usage[k] == Use::None
                            && usage[v] == Use::None =>
                    {
                        Use::Base
                    }
                    ("ite", [c, b, e])
                        if usage[c] == Use::None
                            && usage[b] != Use::Other
                            && usage[e] != Use::Other =>
                    {
                        Use::Base
                    }
                    _ => Use::Other,
                }
            }
            _ => Use::None,
        };
        usage.insert(t, kind);
    }
    usage[rhs] != Use::Other
}

fn exclusive(x: &Term, args: &[Term], uses: &HashMap<&Term, usize>) -> bool {
    let mut delta = HashMap::new();
    let mut pending: Vec<_> = args.iter().collect();
    while let Some(t) = pending.pop() {
        let n = delta.entry(t).or_insert(0);
        *n += 1;
        if *n == uses[t]
            && let Node::App(_, a) = t.node()
        {
            pending.extend(a);
        }
    }
    delta.get(x) == uses.get(x)
}

pub(super) fn slice(assertions: &[BoolTerm], observations: &[Term]) -> Result<Vec<BoolTerm>> {
    peel(assertions, observations, &[], |_, _, _| {})
}

/// Slice as for a decision, then express diagnostic values in terms of the
/// surviving inputs. For x = rhs, every solution extends with x := rhs.
/// Chaining those substitutions recovers the *same* projection as pinning
/// the equations, without retaining diagnostic-only assertion subgraphs.
/// This is only for free existential inputs, never across a binder.
pub(super) fn project(
    assertions: &[BoolTerm],
    observations: &[Term],
) -> Result<(Vec<BoolTerm>, Vec<Term>)> {
    use crate::symbolic::formula::Formula;
    let mut defs = HashMap::new();
    let mut f = Formula::default();
    let roots = peel(assertions, &[], observations, |x, rhs, fixed_point| {
        let value = if fixed_point {
            // rhs is an idempotent array update. Its image on an arbitrary
            // fresh base is exactly the set of fixed points (not just one).
            let Sort::Array { index, element } = x.sort() else {
                unreachable!()
            };
            let seed = f.array_input(format!("base{}", defs.len()), index, element);
            f.substitute(
                std::slice::from_ref(rhs),
                &HashMap::from([(x.clone(), seed)]),
            )
            .pop()
            .unwrap()
        } else {
            rhs.clone()
        };
        defs.insert(x.clone(), value);
    })?;
    // Last-use peeling makes the substitution graph acyclic. Traverse it
    // lazily: never expand a removed definition unless an observation uses it.
    let mut values = HashMap::<&Term, Term>::new();
    let mut stack: Vec<_> = observations.iter().map(|t| (t, false)).collect();
    while let Some((t, expanded)) = stack.pop() {
        if values.contains_key(t) {
            continue;
        }
        let value = if let Some(rhs) = defs.get(t) {
            if !expanded {
                stack.extend([(t, true), (rhs, false)]);
                continue;
            }
            values[rhs].clone()
        } else if let Node::App(op, args) = t.node() {
            if !expanded {
                stack.push((t, true));
                stack.extend(args.iter().map(|a| (a, false)));
                continue;
            }
            if args.iter().all(|a| &values[a] == a) {
                t.clone()
            } else {
                f.app(
                    t.sort(),
                    op,
                    args.iter().map(|a| values[a].clone()).collect(),
                )
            }
        } else {
            t.clone()
        };
        values.insert(t, value);
    }
    Ok((
        roots,
        observations.iter().map(|t| values[t].clone()).collect(),
    ))
}

fn peel(
    assertions: &[BoolTerm],
    observations: &[Term],
    passive: &[Term],
    mut eliminated: impl FnMut(&Term, &Term, bool),
) -> Result<Vec<BoolTerm>> {
    let clauses = conjuncts(assertions);
    if !clauses.iter().any(|t| equation(t).is_some()) {
        return Ok(assertions.to_vec());
    }

    // Count incoming DAG edges, not root-to-leaf paths. Open candidate
    // equalities here so that a separate use of the equality itself (e.g.
    // as a guard or observation) also protects its operands.
    let mut uses = HashMap::<&Term, usize>::new();
    let mut definitions = HashMap::<&Term, Vec<usize>>::new();
    let mut pending: Vec<_> = observations.iter().collect();
    for (i, &t) in clauses.iter().enumerate() {
        if let Some(args) = equation(t) {
            for a in args {
                if matches!(a.node(), Node::Input(_)) {
                    definitions.entry(a).or_default().push(i);
                }
                pending.push(a);
            }
        } else {
            pending.push(t);
        }
    }
    let mut symbols = HashMap::new();
    while let Some(t) = pending.pop() {
        let n = uses.entry(t).or_default();
        *n += 1;
        if *n == 1 {
            match t.node() {
                Node::App(_, args) => pending.extend(args),
                Node::Input(name) if symbols.insert((t.namespace(), name), t.sort()).is_some() => {
                    return Err(Error("input symbol has inconsistent sorts".into()));
                }
                _ => (),
            }
        }
    }

    // A passive projection does not pin definitions, but still shares the
    // original query's symbol table (including inputs about to be removed).
    for t in crate::symbolic::formula::reachable(passive) {
        if let Node::Input(name) = t.node()
            && symbols
                .insert((t.namespace(), name), t.sort())
                .is_some_and(|s| s != t.sort())
        {
            return Err(Error("input symbol has inconsistent sorts".into()));
        }
    }

    // If x occurs only in x = rhs, every remaining assignment extends by
    // x := rhs. Peeling consumers first applies this identity across frame
    // links. Multiple writers, cyclic equations and lasso closure are not
    // assumed consistent: only an actual last use permits elimination.
    let mut unused: Vec<_> = definitions
        .keys()
        .copied()
        .filter(|x| uses[x] == 1)
        .collect();
    let mut removed = vec![false; clauses.len()];
    let observed: HashSet<_> = observations.iter().collect();
    let arrays: Vec<_> = definitions
        .keys()
        .copied()
        .filter(|x| matches!(x.sort(), Sort::Array { .. }) && !observed.contains(x))
        .collect();
    let mut self_updates = Vec::new();
    loop {
        let (i, x, fixed_point) = if let Some(x) = unused.pop() {
            if uses[x] != 1 {
                continue;
            }
            let Some(&i) = definitions[x].iter().find(|&&i| !removed[i]) else {
                continue;
            };
            (i, x, false)
        } else if let Some((i, x)) = self_updates.pop() {
            if removed[i] {
                continue;
            }
            (i, x, true)
        } else {
            for &x in &arrays {
                let mut defs = definitions[x].iter().copied().filter(|&i| !removed[i]);
                let Some(i) = defs.next() else { continue };
                if defs.next().is_some() {
                    continue;
                }
                let args = equation(clauses[i]).unwrap();
                let rhs = &args[usize::from(&args[0] == x)];
                if exclusive(x, args, &uses) && base_only(x, rhs) {
                    self_updates.push((i, x));
                }
            }
            if self_updates.is_empty() {
                break;
            }
            continue;
        };
        removed[i] = true;
        let args = equation(clauses[i]).unwrap();
        eliminated(x, &args[usize::from(&args[0] == x)], fixed_point);
        pending.extend(args);
        while let Some(t) = pending.pop() {
            let n = uses.get_mut(t).unwrap();
            *n -= 1;
            if *n == 0 {
                // Removing an unencodable expression must not hide an error.
                super::validate_dropped(t)?;
                if let Node::App(_, args) = t.node() {
                    pending.extend(args);
                }
            } else if *n == 1 && definitions.contains_key(t) {
                unused.push(t);
            }
        }
    }
    Ok(clauses
        .into_iter()
        .zip(removed)
        .filter(|(_, gone)| !gone)
        .map(|(t, _)| BoolTerm::try_from(t.clone()).unwrap())
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::{Backend, Query, native::ffi};
    use crate::symbolic::formula::Formula;

    fn status(q: &Query, backend: Backend) -> u8 {
        ffi::native_solve(
            backend.code(),
            &q.wire.validate().unwrap(),
            &q.wire.assertions,
            &q.wire.observations,
            10_000,
        )
        .unwrap()
        .status
    }

    #[test]
    fn bounded_projection_preserves_every_observable_assignment() {
        let mut f = Formula::default();
        let select = f.bool_input("enable".into());
        let a = f.bool_input("data".into());
        let history = f.bool_input("old_sample".into());
        let next = f.bool_input("q1".into());
        let last = f.bool_input("q2".into());
        let scratch = f.bool_input("unused1".into());
        let scratch2 = f.bool_input("unused2".into());
        let update = f.ite(select.clone(), a.clone(), history.clone());
        let update = f.eq(next.clone(), update.clone());
        let next_frame = f.eq(last.clone(), next.clone());
        let dead1 = f.eq(scratch.clone(), a.clone());
        let dead2 = f.eq(scratch2, scratch);
        let live = f.and(update, next_frame);
        let dead = f.and(dead1, dead2);
        let raw = f.and(live, dead);
        let visible = [select, a, history, last];
        let observed = visible.iter().cloned().map(Into::into).collect::<Vec<_>>();
        let sliced = slice(std::slice::from_ref(&raw), &observed).unwrap();
        let short = Query::encode(&sliced, &observed).unwrap();
        assert!(
            short.wire.nodes.len()
                < Query::encode(std::slice::from_ref(&raw), &observed)
                    .unwrap()
                    .wire
                    .nodes
                    .len()
        );
        for mask in 0..16 {
            let pins: Vec<_> = visible
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    if mask & (1 << i) == 0 {
                        f.not(v.clone())
                    } else {
                        v.clone()
                    }
                })
                .collect();
            // Slice first, then fix the observation values, so the test compares
            // the two projected model sets rather than just a pair of SAT answers.
            let mut full = pins.clone();
            full.push(raw.clone());
            let mut reduced = pins;
            reduced.extend(sliced.iter().cloned());
            let full = Query::encode(&full, &[]).unwrap();
            let reduced = Query::encode(&reduced, &[]).unwrap();
            let expected =
                (mask & 8 != 0) == (if mask & 1 != 0 { mask & 2 } else { mask & 4 } != 0);
            for b in Backend::ALL {
                let s = status(&full, b);
                assert_eq!(s, if expected { 1 } else { 2 });
                assert_eq!(status(&reduced, b), s);
            }
        }
    }

    #[test]
    fn passive_projections_reconstruct_chains_and_array_fixed_points() {
        let mut f = Formula::default();
        let a = f.bool_input("a".into());
        let b = f.bool_input("b".into());
        let c = f.bool_input("c".into());
        let not_a = f.not(a.clone());
        let clauses = [f.eq(b.clone(), not_a), f.eq(c.clone(), b.clone())];
        let observations = [a.into(), b.into(), c.into()];
        let (lean, terms) = project(&clauses, &observations).unwrap();
        assert_eq!(lean, slice(&clauses, &[]).unwrap());
        assert!(lean.is_empty());
        // Compare all joint assignments, not just equisatisfiability.
        for mask in 0..8 {
            let pin = |f: &mut Formula, vars: &[Term]| {
                vars.iter()
                    .enumerate()
                    .map(|(i, t)| {
                        let t = BoolTerm::try_from(t.clone()).unwrap();
                        if mask & (1 << i) != 0 { t } else { f.not(t) }
                    })
                    .collect::<Vec<_>>()
            };
            let mut raw = pin(&mut f, &observations);
            raw.extend(clauses.clone());
            let projected = pin(&mut f, &terms);
            let expected = status(&Query::encode(&raw, &[]).unwrap(), Backend::Z3);
            assert_eq!(
                status(&Query::encode(&projected, &[]).unwrap(), Backend::Z3),
                expected
            );
        }
        let x = f.array_input("x".into(), 1, 1);
        let zero = f.bits(1, 0);
        let one = f.bits(1, 1);
        let updated = f.store(x.clone(), zero.clone(), one.clone());
        let eq = f.eq(x.clone(), updated);
        let reads = [f.select(x.clone(), zero.clone()), f.select(x, one.clone())];
        let (roots, terms) = project(&[eq], &reads).unwrap();
        assert!(roots.is_empty());
        for (v, expected) in [(zero.clone(), 2), (one.clone(), 1)] {
            for other in [&zero, &one] {
                let pins = [
                    f.eq(terms[0].clone(), v.clone()),
                    f.eq(terms[1].clone(), other.clone()),
                ];
                assert_eq!(
                    status(&Query::encode(&pins, &[]).unwrap(), Backend::Z3),
                    expected
                );
            }
        }
    }

    #[test]
    fn passive_projections_preserve_assertion_cache_keys_without_losing_bindings() {
        let mut f = Formula::default();
        let x = f.bool_input("x".into());
        let y = f.bool_input("y".into());
        let history = f.bool_input("history".into());
        let enabled = f.or(x.clone(), y);
        let next = f.not(x);
        let update = f.eq(history.clone(), next);
        let assertions = [enabled, update];
        let obs = [history.into()];
        let plain = Query::new(&assertions, &[]).unwrap();
        let pinned = Query::new(&assertions, &obs).unwrap();
        let passive = Query::projected(&assertions, &obs).unwrap();
        assert_ne!(pinned.digests().0, plain.digests().0);
        assert_eq!(passive.digests().0, plain.digests().0);
        assert!(passive.digests().1.is_some());
        // Slicing must not hide a symbol with incompatible sorts.
        let invalid = f.input("history".into(), 2);
        assert!(Query::projected(&assertions, &[invalid]).is_err());
    }

    #[test]
    fn cycles_conflicts_and_reused_equations_are_not_dead_updates() {
        let mut f = Formula::default();
        let x = f.bool_input("x".into());
        let y = f.bool_input("y".into());
        let eq = f.eq(x.clone(), y.clone());
        let not_y = f.not(y.clone());
        let cycle = f.eq(x.clone(), not_y);
        let t = f.boolean(true);
        let z = f.boolean(false);
        let one = f.eq(x.clone(), t);
        let zero = f.eq(x, z);
        let redundant = f.bool_input("scratch".into());
        let redundant = f.eq(redundant, y.clone());
        let guard = f.not(eq.clone());
        let guard = f.or(guard, y.clone());
        let no_y = f.not(y);
        for core in [
            vec![cycle, eq.clone()],
            vec![one, zero],
            vec![eq, guard, no_y],
        ] {
            let mut terms = core;
            terms.push(redundant.clone());
            for b in Backend::ALL {
                assert_eq!(status(&Query::new(&terms, &[]).unwrap(), b), 2);
            }
        }
        // Even an entirely unobserved contradictory subsystem cannot disappear.
        // Nor may an ill-typed or unsupported RHS become a satisfiable query.
        let a = f.input("a".into(), 2);
        let dest = f.input("out".into(), 2);
        let bad = f.bv("unknown_op", a.clone(), a);
        assert!(Query::new(&[f.eq(dest, bad)], &[]).is_err());
    }

    #[test]
    fn backward_frame_selection_agrees_with_all_boundary_links() {
        fn baseline(frames: &[BoolTerm], links: &[(Term, Term)]) -> Query {
            let mut f = Formula::default();
            let mut terms = Vec::new();
            let mut previous = Vec::new();
            for frame in frames {
                let mut roots = vec![frame.clone().into()];
                roots.extend(links.iter().map(|(pre, _)| pre.clone()));
                roots.extend(links.iter().map(|(_, post)| post.clone()));
                let fresh = Formula::fresh_frame(&roots);
                terms.push(BoolTerm::try_from(fresh[0].clone()).unwrap());
                for (a, b) in previous.drain(..).zip(&fresh[1..]) {
                    terms.push(f.eq(a, b.clone()));
                }
                previous.extend_from_slice(&fresh[1 + links.len()..]);
            }
            Query::encode(&terms, &[]).unwrap()
        }
        let mut f = Formula::default();
        let x = f.bool_input("x".into());
        let y = f.bool_input("y".into());
        let next = f.bool_input("next".into());
        let junk = f.bool_input("irrelevant".into());
        let zero = f.boolean(false);
        let one = f.boolean(true);
        let xy = f.and(x.clone(), y.clone());
        let flip = f.not(x.clone());
        let tick = f.eq(next.clone(), flip);
        let junk_update = f.eq(junk.clone(), y.clone());
        let step = f.and(tick, junk_update);
        let start = f.and(x.clone(), step.clone());
        let ordinary = vec![
            (x.clone().into(), next.clone().into()),
            (y.clone().into(), junk.into()),
        ];
        let bad_constant = (zero.clone().into(), one.clone().into());
        let aliases = [(x.clone().into(), zero.into()), (xy.into(), one.into())];
        for (extra, end, expected) in [
            (vec![], x.clone(), 1),
            (vec![], f.not(x.clone()), 2),
            (vec![bad_constant], x.clone(), 2),
            (aliases.to_vec(), x, 2),
        ] {
            let mut links = ordinary.clone();
            links.extend(extra);
            let frames = [start.clone(), step.clone(), end];
            let full = baseline(&frames, &links);
            let sliced = Query::bounded_path(&frames, &links).unwrap();
            for b in Backend::ALL {
                assert_eq!(status(&full, b), expected);
                assert_eq!(status(&sliced, b), expected);
            }
        }
    }

    #[test]
    fn partial_array_fixed_points_require_exclusive_base_uses() {
        let mut f = Formula::default();
        let x = f.array_input("x".into(), 1, 1);
        let k = f.bits(1, 1);
        let guard = f.bool_input("guard".into());
        let v = f.input("v".into(), 1);
        let update = f.store(x.clone(), k.clone(), v.clone());
        let conditional = f.ite(guard, update.clone(), x.clone());
        let read = f.select(x.clone(), k.clone());
        let bit_set = f.eq(read.clone(), k.clone());
        for rhs in [update.clone(), conditional] {
            let eq = f.eq(rhs.clone(), x.clone());
            assert!(slice(std::slice::from_ref(&eq), &[]).unwrap().is_empty());
            // A shared internal node (not just an observed input) pins x too.
            for observed in [&x, &rhs] {
                assert_eq!(
                    slice(std::slice::from_ref(&eq), std::slice::from_ref(observed)).unwrap(),
                    std::slice::from_ref(&eq)
                );
            }
            let clauses = [eq, bit_set.clone()];
            assert_eq!(slice(&clauses, &[]).unwrap(), clauses);
        }
        let complement = f.bv_not(read.clone());
        for rhs in [
            f.store(x.clone(), k.clone(), complement),
            f.store(x.clone(), read, v),
            f.ite(bit_set, update, x.clone()),
        ] {
            let eq = f.eq(x.clone(), rhs);
            assert_eq!(slice(std::slice::from_ref(&eq), &[]).unwrap(), [eq]);
        }
    }

    #[test]
    fn missing_extension_projects_unused_shared_entry_cone() {
        let mut f = Formula::default();
        let live = f.bool_input("live".into());
        let dead = f.input("dead_anchor".into(), 320);
        let local = f.input("round_local".into(), 320);
        let data = f.input("entry_data".into(), 320);
        let entry_rhs = f.bv("bvmul", data.clone(), data);
        let entry_eq = f.eq(dead.clone(), entry_rhs);
        let round_eq = f.eq(local, dead.clone());
        let round = f.and(live.clone(), round_eq);
        let failed = f.not(round);
        for admitted in [true, false] {
            let pin = if admitted {
                live.clone()
            } else {
                f.not(live.clone())
            };
            let entry = f.and(entry_eq.clone(), pin);
            let q = Query::missing_extension(&entry, &failed, &[live.clone().into(), dead.clone()])
                .unwrap();
            assert!(q.wire.nodes.iter().all(|(s, _)| *s == Sort::Bool));
            for b in Backend::ALL {
                assert_eq!(status(&q, b), if admitted { 2 } else { 1 });
            }
        }
    }

    #[test]
    fn missing_extension_slices_dead_locals_exactly() {
        let mut f = Formula::default();
        let s = f.bool_input("shared".into());
        let l_live = f.bool_input("live".into());
        let l_dead = f.bool_input("dead".into());
        let l_dead2 = f.bool_input("dead2".into());
        let e_dead = f.bool_input("entry_dead".into());
        let entry_dead_eq = f.eq(e_dead, s.clone());
        let entry = f.and(s.clone(), entry_dead_eq);
        // Extension exists iff shared is true (choose l_live = s); dead locals must slice away.
        let ext_live = f.eq(l_live.clone(), s.clone());
        let ext_dead1 = f.eq(l_dead.clone(), l_live);
        let ext_dead2 = f.eq(l_dead2, l_dead);
        let ext_dead = f.and(ext_dead1, ext_dead2);
        let ext = f.and(ext_live, ext_dead);
        let failed = f.not(ext);
        let q = Query::missing_extension(&entry, &failed, &[s.clone().into()]).unwrap();
        // Because `s` is true in entry and ext is satisfiable for `l_live = true`,
        // `exists s. entry(s) & forall L. !ext(s, L)` must be UNSAT (status 2).
        for b in Backend::ALL {
            assert_eq!(status(&q, b), 2);
        }
        // Now make extension require `!s` while entry requires `s`: missing_extension must be SAT (1).
        let not_s = f.not(s.clone());
        let live_b = f.bool_input("live_b".into());
        let bad_ext_live = f.eq(live_b, not_s.clone());
        let bad_ext_req = f.and(bad_ext_live, not_s);
        let dead_b = f.bool_input("dead_b".into());
        let bad_dead = f.eq(dead_b, s.clone());
        let bad_ext = f.and(bad_ext_req, bad_dead);
        let bad_failed = f.not(bad_ext);
        let q_sat = Query::missing_extension(&entry, &bad_failed, &[s.into()]).unwrap();
        for b in Backend::ALL {
            assert_eq!(status(&q_sat, b), 1);
        }
    }
}
