use super::*;
use crate::solver::{
    Config, Portfolio,
    query::{WireQuery, WireTerm},
};
use crate::symbolic::formula::Formula;
use std::{sync::Arc, time::Duration};

fn query(nodes: Vec<(Sort, WireNode)>, assertions: Vec<u32>) -> Query {
    let wire = WireQuery {
        nodes,
        assertions,
        observations: vec![],
    };
    wire.validate().unwrap();
    Query { wire }
}
fn input(name: &str) -> WireNode {
    WireNode::Input(name.into())
}
fn app(op: &str, args: &[usize]) -> WireNode {
    WireNode::App(op.into(), args.iter().copied().map(WireTerm).collect())
}

#[test]
fn digest_tracks_sharing_not_names_or_wire_indices() {
    let a = query(
        vec![
            (Sort::Bool, input("v0_x")),
            (Sort::Bool, input("v1_y")),
            (Sort::Bool, app("=", &[0, 1])),
        ],
        vec![2, 0],
    );
    let mut b = query(
        vec![
            (Sort::Bool, input("unused")),
            (Sort::Bool, input("history_77")),
            (Sort::Bool, input("v527_z")),
            (Sort::Bool, app("=", &[2, 1])),
        ],
        vec![3, 2],
    );
    let digest = a.assertion_digest();
    assert_eq!(b.assertion_digest(), digest);
    b.wire.assertions[1] = 1; // Same serialized nodes, different root reference (RHS vs LHS).
    assert_ne!(b.assertion_digest(), digest);
    // Top-level assertion conjunction is order- and duplicate-insensitive.
    b.wire.assertions = vec![2, 3];
    assert_eq!(b.assertion_digest(), digest);
    b.wire.assertions = vec![3, 2, 3];
    assert_eq!(b.assertion_digest(), digest);
    b.wire.assertions = vec![3, 2];
    let obs_key = {
        let mut x = b.clone();
        x.wire.observations = vec![2, 1];
        x.observed_digest().unwrap()
    };
    let obs_reordered = {
        let mut x = b.clone();
        x.wire.assertions = vec![2, 3, 2];
        x.wire.observations = vec![2, 1];
        x.observed_digest().unwrap()
    };
    assert_eq!(obs_reordered, obs_key);
    b.wire.nodes[3].1 = app("=", &[2, 2]);
    assert_ne!(b.assertion_digest(), digest);
    b.wire.nodes[3].1 = app("or", &[2, 1]);
    assert_ne!(b.assertion_digest(), digest);
    let key = b.assertion_digest();
    b.wire.observations.extend([1, 0]); // an assertion operand and an otherwise unreachable node
    assert_eq!(b.assertion_digest(), key);
}

#[test]
fn digest_distinguishes_sorts_and_literal_payloads() {
    let equality = |sort, rhs| {
        query(
            vec![
                (sort, input("x")),
                (sort, rhs),
                (Sort::Bool, app("=", &[0, 1])),
            ],
            vec![2],
        )
        .assertion_digest()
    };
    let mut keys = std::collections::HashSet::new();
    for sort in [
        Sort::Bool,
        Sort::Bits(4),
        Sort::Bits(8),
        Sort::Array {
            index: 1,
            element: 4,
        },
        Sort::Array {
            index: 2,
            element: 4,
        },
        Sort::Array {
            index: 1,
            element: 8,
        },
    ] {
        assert!(keys.insert(equality(sort, input("y"))));
        for bit in [false, true] {
            let digits = |w: u32| (if bit { "1" } else { "0" }).repeat(w as usize);
            let node = match sort {
                Sort::Bool => WireNode::Bool(bit),
                Sort::Bits(w) => WireNode::Bits(digits(w)),
                Sort::Array { element, .. } => WireNode::ConstArray(digits(element)),
            };
            assert!(keys.insert(equality(sort, node)));
        }
    }
}

#[test]
fn quantified_bodies_preserve_scope_but_not_binder_order_or_spelling() {
    let extension = |prefix: &str, shared: bool| {
        let mut f = Formula::default();
        let x = f.bool_input(format!("{prefix}_x"));
        let y = f.bool_input(format!("{prefix}_y"));
        let shared = if shared {
            vec![x.clone().into()]
        } else {
            vec![]
        };
        let body = f.or(x, y);
        Query::missing_extension(&f.boolean(true), &body, &shared).unwrap()
    };
    let digest = extension("history_0", false).assertion_digest();
    let mut renamed = extension("history_123", false);
    let (_, WireNode::Forall { variables, .. }) = renamed.wire.nodes.last_mut().unwrap() else {
        panic!("expected binder");
    };
    assert_eq!(variables.len(), 2);
    variables.reverse();
    assert_eq!(renamed.assertion_digest(), digest);
    assert_ne!(extension("history_0", true).assertion_digest(), digest);
}

#[test]
fn digest_walks_a_deep_wire_iteratively() {
    let mut nodes = vec![(Sort::Bool, input("x"))];
    for i in 0..50_000 {
        nodes.push((Sort::Bool, app("not", &[i])));
    }
    let deep = query(nodes, vec![50_000]);
    assert_ne!(
        deep.assertion_digest(),
        Query::new(&[], &[]).unwrap().assertion_digest()
    );
}

#[test]
fn only_definite_entries_affect_fifo() {
    let cache = SolverCache::with_capacity(2);
    cache.insert([0; 32], Status::Sat).unwrap();
    cache.insert([1; 32], Status::Unsat).unwrap();
    assert!(cache.insert([0; 32], Status::Unsat).is_err());
    assert!(cache.insert([1; 32], Status::Sat).is_err());
    for s in [
        Status::Unknown,
        Status::Timeout,
        Status::Error,
        Status::Cancelled,
    ] {
        cache.insert([2; 32], s).unwrap();
        cache.insert([0; 32], s).unwrap();
        assert_eq!(cache.get(&[2; 32]), None);
        assert_eq!(cache.get(&[0; 32]), Some(Status::Sat));
    }
    cache.insert([0; 32], Status::Sat).unwrap();
    cache.insert([2; 32], Status::Sat).unwrap();
    assert_eq!(cache.get(&[0; 32]), None);
    assert_eq!(cache.get(&[1; 32]), Some(Status::Unsat));
    assert_eq!(
        cache.stats(),
        CacheStats {
            hits: 5,
            misses: 5,
            entries: 2
        }
    );
    let zero = SolverCache::with_capacity(0);
    zero.insert([0; 32], Status::Sat).unwrap();
    assert_eq!(zero.stats(), CacheStats::default());
}

#[test]
fn short_portfolio_shares_definite_verdicts() {
    let cache = Arc::new(SolverCache::new());
    let q = Query::new(&[], &[]).unwrap();
    cache.insert(q.assertion_digest(), Status::Sat).unwrap();
    let solver = Portfolio::new(Config::new("/no-worker"))
        .unwrap()
        .with_cache(cache.clone())
        .short(Duration::from_secs(1));
    assert_eq!(solver.check(&q).unwrap().status, Status::Sat);
    assert_eq!(cache.stats().hits, 1);
}

#[test]
fn unknown_timeout_bound_and_fifo_are_independent_of_definite_entries() {
    let c = SolverCache::with_capacity(2);
    let [a, b, x, y, z] = [1, 2, 3, 4, 5].map(|n| [n; 32]);
    c.insert(a, Status::Sat).unwrap();
    c.insert(b, Status::Unsat).unwrap();
    c.insert_unknown(x, 100);
    c.insert_unknown(y, 100);
    c.insert_unknown(x, 5000);
    c.insert_unknown(x, 1000);
    for t in [1, 4999, 5000] {
        assert_eq!(c.get_for_timeout(&x, t), Some(Status::Unknown));
    }
    assert_eq!(c.get_for_timeout(&x, 10000), None);
    assert_eq!(
        c.get_for_query(&x, Some(&y), 5000),
        Some((Status::Unknown, vec![]))
    );
    assert_eq!(c.get_for_query(&x, Some(&y), 10000), None);
    c.insert_unknown(z, 5000); // updating x didn't change its FIFO position
    assert_eq!(c.get_for_timeout(&x, 1), None);
    assert_eq!(c.get_for_timeout(&y, 100), Some(Status::Unknown));
    assert_eq!(
        (c.get(&a), c.get(&b)),
        (Some(Status::Sat), Some(Status::Unsat))
    );
    c.insert(z, Status::Unsat).unwrap();
    c.insert_unknown(z, 7000);
    assert_eq!(c.get_for_timeout(&z, u64::MAX), Some(Status::Unsat));
    c.insert(a, Status::Sat).unwrap();
    c.insert(x, Status::Sat).unwrap(); // eject z; its old negative entry cannot resurface
    assert_eq!(c.get_for_timeout(&z, 1), None);
    let disabled = SolverCache::with_capacity(0);
    disabled.insert_unknown(z, 1);
    assert_eq!(disabled.get_for_timeout(&z, 1), None);
}

#[test]
fn joint_digest_preserves_projection_order_and_sharing_across_both_root_lists() {
    let mut q = query(
        vec![
            (Sort::Bool, input("x")),
            (Sort::Bool, input("y")),
            (Sort::Bool, app("or", &[0, 1])),
            (Sort::Bool, input("z1")),
            (Sort::Bool, input("z2")),
        ],
        vec![2],
    );
    assert!(q.observed_digest().is_none());
    let mut key = |obs: &[u32]| {
        q.wire.observations = obs.to_vec();
        q.observed_digest().unwrap()
    };
    assert_ne!(key(&[0]), key(&[1]));
    assert_ne!(key(&[0, 1]), key(&[1, 0]));
    assert_ne!(key(&[3, 3]), key(&[3, 4]));
    assert_ne!(key(&[0]), key(&[3]));
    let joint = key(&[3, 0, 1, 3]);
    let mut renamed = query(
        vec![
            (Sort::Bool, input("obs")),
            (Sort::Bool, input("rhs")),
            (Sort::Bool, input("unused")),
            (Sort::Bool, input("lhs")),
            (Sort::Bool, app("or", &[3, 1])),
        ],
        vec![4],
    );
    renamed.wire.observations = vec![0, 3, 1, 0];
    assert_eq!(renamed.observed_digest(), Some(joint));
    renamed.wire.assertions.clear();
    assert_ne!(renamed.observed_digest(), Some(joint));
    let mut widths = std::collections::HashSet::new();
    for sort in [Sort::Bool, Sort::Bits(1), Sort::Bits(8)] {
        let mut q = query(vec![(sort, input("z"))], vec![]);
        q.wire.observations.push(0);
        assert!(widths.insert(q.observed_digest().unwrap()));
    }
}

#[test]
fn model_fifo_is_independent_and_updates_do_not_refresh_age() {
    let c = SolverCache::with_capacity(2);
    let [sat, unsat, unknown, a, b, d] = [1, 2, 3, 4, 5, 6].map(|n| [n; 32]);
    c.insert(sat, Status::Sat).unwrap();
    c.insert(unsat, Status::Unsat).unwrap();
    c.insert_unknown(unknown, 200);
    let model = |v| vec![ModelValue::Bool(v)];
    c.insert_model(a, model(false));
    c.insert_model(b, model(true));
    c.insert_model(a, model(true));
    assert_eq!(
        c.get_for_query(&sat, Some(&a), 1),
        Some((Status::Sat, model(true)))
    );
    c.insert_model(d, model(false));
    assert_eq!(c.get_for_query(&sat, Some(&a), 1), None);
    assert_eq!(
        c.get_for_query(&unknown, Some(&a), 200),
        Some((Status::Unknown, vec![]))
    );
    assert_eq!(
        c.get_for_query(&unsat, Some(&b), 1),
        Some((Status::Unsat, vec![]))
    );
    assert_eq!(
        (c.get(&sat), c.get(&unsat)),
        (Some(Status::Sat), Some(Status::Unsat))
    );
    c.insert(a, Status::Sat).unwrap(); // eject definite SAT; its remaining projection still suffices
    assert_eq!(
        c.get_for_query(&sat, Some(&b), 1),
        Some((Status::Sat, model(true)))
    );
    assert_eq!(c.stats().entries, 2);
}

#[test]
fn model_storage_enforces_both_caps_including_on_replacement() {
    let c = SolverCache::new();
    let a = [1; 32];
    let b = [2; 32];
    let half = || vec![ModelValue::Bits("0".repeat(MAX_MODEL_CACHE_BYTES / 2))];
    c.insert_model(a, half());
    c.insert_model(b, vec![ModelValue::Bool(false)]);
    c.insert_model(b, half()); // both half-sized strings plus their slots don't fit
    {
        let inner = c.inner.lock().unwrap();
        assert_eq!(inner.models_fifo, [b]);
        assert_eq!(inner.model_bytes, model_size_bytes(&inner.models[&b]));
    }
    c.insert_model(b, vec![ModelValue::Bool(true)]);
    c.insert_model(b, vec![ModelValue::Bits("0".repeat(MAX_MODEL_CACHE_BYTES))]); // too big, ignore
    assert_eq!(
        c.inner.lock().unwrap().model_bytes,
        std::mem::size_of::<ModelValue>()
    );
    for n in 0u32..4096 {
        let mut key = [0; 32];
        key[..4].copy_from_slice(&n.to_le_bytes());
        c.insert_model(key, vec![ModelValue::Bool(false)]);
    }
    let inner = c.inner.lock().unwrap();
    assert_eq!(inner.models.len(), 4096);
    assert!(!inner.models.contains_key(&b));
    let disabled = SolverCache::with_capacity(0);
    disabled.insert_model(a, vec![ModelValue::Bool(false)]);
    assert!(disabled.inner.lock().unwrap().models.is_empty());
}
