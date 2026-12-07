//! Independent finite-domain oracles for the native Bool / bit-vector boundary.
use super::{
    Backend,
    native::ffi,
    query::{WireNode, WireQuery, WireTerm},
};
use crate::symbolic::formula::{BoolTerm, Formula, Sort, Term};

fn check(assertions: &[BoolTerm], observations: &[Term], expected: &[String]) {
    let query = super::Query::new(assertions, observations).unwrap();
    let nodes = query.wire.validate().unwrap();
    for backend in Backend::ALL {
        let answer = ffi::native_solve(
            backend.code(),
            &nodes,
            &query.wire.assertions,
            &query.wire.observations,
            30_000,
        )
        .unwrap();
        assert_eq!(answer.status, 1, "{backend:?}: {}", answer.reason);
        assert_eq!(answer.values, expected, "{backend:?}");
    }
}

#[test]
fn quantified_round_may_choose_a_different_move_for_each_entry() {
    let mut f = Formula::default();
    let state = f.input("state".into(), 3);
    let choice = f.input("choice".into(), 3);
    let matches = f.eq(state.clone(), choice.clone());
    let zero = f.bits(3, 0);
    let only_zero = f.eq(choice, zero);
    let partial = f.and(matches.clone(), only_zero);
    for (round, expected) in [(matches, 2), (partial, 1)] {
        let q = super::Query::missing_extension(
            &f.boolean(true),
            &f.not(round),
            std::slice::from_ref(&state),
        )
        .unwrap();
        for backend in Backend::ALL {
            let answer = ffi::native_solve(
                backend.code(),
                &q.wire.validate().unwrap(),
                &q.wire.assertions,
                &[],
                10_000,
            )
            .unwrap();
            assert_eq!(answer.status, expected, "{backend:?}: {}", answer.reason);
        }
    }
}

#[test]
fn missing_extension_observes_only_free_entry_values() {
    use super::Query;
    let mut f = Formula::default();
    let state = f.input("state".into(), 3);
    let local = f.input("move".into(), 3);
    let extra = f.input("entry_only".into(), 3);
    let two = f.bits(3, 2);
    let five = f.bits(3, 5);
    let enabled = f.bv_compare("bvult", state.clone(), two.clone());
    let valid_move = f.bv_compare("bvult", local.clone(), two);
    let round = f.and(enabled, valid_move);
    let failed = f.not(round);
    let entry_extra = f.eq(extra.clone(), five);
    for (v, expected) in [(2, 1), (1, 2)] {
        let bits = f.bits(3, v);
        let here = f.eq(state.clone(), bits);
        let entry = f.and(here, entry_extra.clone());
        let shared = std::slice::from_ref(&state);
        let obs = [state.clone(), extra.clone()];
        let q = Query::missing_extension_observed(&entry, &failed, shared, &obs).unwrap();
        let mut decision = q.clone();
        decision.wire.observations.clear();
        assert_eq!(q.assertion_digest(), decision.assertion_digest());
        assert!(
            q.wire
                .nodes
                .iter()
                .any(|(_, n)| matches!(n, WireNode::Forall { .. }))
        );
        assert!(
            Query::missing_extension_observed(
                &entry,
                &failed,
                shared,
                std::slice::from_ref(&local)
            )
            .is_err()
        );
        let array = f.array_input("mem".into(), 2, 8);
        assert!(Query::missing_extension_observed(&entry, &failed, shared, &[array]).is_err());
        for b in Backend::ALL {
            let a = ffi::native_solve(
                b.code(),
                &q.wire.validate().unwrap(),
                &q.wire.assertions,
                &q.wire.observations,
                10_000,
            )
            .unwrap();
            assert_eq!(a.status, expected, "{b:?}: {}", a.reason);
            if expected == 1 {
                assert_eq!(a.values, ["010", "101"], "{b:?}");
            }
        }
    }
}

#[test]
fn bounded_path_observes_the_reached_frame_not_an_earlier_copy() {
    use super::{Query, path::Ports};
    let mut f = Formula::default();
    let pre = f.input("before".into(), 3);
    let post = f.input("after".into(), 3);
    let zero = f.bits(3, 0);
    let one = f.bits(3, 1);
    let init = f.eq(pre.clone(), zero);
    let next = f.bv("bvadd", pre.clone(), one);
    let step = f.eq(post.clone(), next);
    let first = f.and(init, step.clone());
    let ports = Ports::new(&[(pre.clone(), post)]).unwrap();
    let query =
        Query::bounded_path_observed(&[first, step, f.boolean(true)], &ports, &[pre]).unwrap();
    for b in Backend::ALL {
        let a = ffi::native_solve(
            b.code(),
            &query.wire.validate().unwrap(),
            &query.wire.assertions,
            &query.wire.observations,
            10_000,
        )
        .unwrap();
        assert_eq!(a.status, 1, "{b:?}: {}", a.reason);
        assert_eq!(a.values, ["010"], "{b:?}");
    }
}

#[test]
fn auxiliary_state_preserves_simultaneous_updates_unknown_bits_and_initial_freedom() {
    use crate::symbolic::auxiliary::Auxiliary;
    let mut f = Formula::default();
    let event = f.bool_input("sample".into());
    let a = f.logic_input("saved_a", 2, false, true);
    let b = f.logic_input("saved_b", 2, false, true);
    let next_a = f.logic_input("next_a", 2, false, true);
    let next_b = f.logic_input("next_b", 2, false, true);
    let valid = f.bool_input("valid".into());
    let next_valid = f.bool_input("next_valid".into());
    let update_a = f.logic_ite(event.clone(), b.clone(), a.clone());
    let update_b = f.logic_ite(event.clone(), a.clone(), b.clone());
    let update_valid = f.or(event.clone(), valid.clone());
    let initial_a = f.logic_x(2, false);
    let initial_valid = f.boolean(false);
    let mut auxiliary = Auxiliary::new(&mut f);
    auxiliary.define_logic(&mut f, &a, &next_a, &update_a, Some(&initial_a));
    auxiliary.define_logic(&mut f, &b, &next_b, &update_b, None);
    auxiliary.define(
        &mut f,
        valid.clone(),
        next_valid.clone(),
        update_valid,
        Some(initial_valid),
    );

    // A simultaneous swap must not substitute an already updated value into
    // the second cell. The two rails must also retain X versus Z on a hold.
    let replaced = f.substitute(
        &[a.payload(), a.special(), b.payload(), b.special()],
        &auxiliary.updates,
    );
    let mut observed = vec![
        next_a.payload(),
        next_a.special(),
        next_b.payload(),
        next_b.special(),
    ];
    observed.extend(replaced);
    observed.push(next_valid.into());
    let values = [
        (f.logic_known(2, 0, false), ["00", "00"]),
        (f.logic_known(2, 3, false), ["11", "00"]),
        (f.logic_x(2, false), ["00", "11"]),
        (f.logic_z(2, false), ["11", "11"]),
    ];
    for (av, abits) in &values {
        for (bv, bbits) in &values {
            for sampled in [false, true] {
                let selected = f.boolean(sampled);
                let assertions = [
                    auxiliary.relation.clone(),
                    f.same_value(a.clone(), av.clone()),
                    f.same_value(b.clone(), bv.clone()),
                    f.eq(event.clone(), selected),
                    f.not(valid.clone()),
                ];
                let (left, right) = if sampled {
                    (bbits, abits)
                } else {
                    (abits, bbits)
                };
                let mut expected: Vec<String> = left
                    .iter()
                    .chain(right)
                    .cycle()
                    .take(8)
                    .map(|s| (*s).into())
                    .collect();
                expected.push(sampled.to_string());
                check(&assertions, &observed, &expected);
            }
        }
    }
    // Omitting B's initializer leaves every four-state value available; it
    // does not mean zero, whereas A and valid have explicit initial values.
    for (bv, bbits) in &values {
        let premise = f.same_value(b.clone(), bv.clone());
        check(
            &[auxiliary.initial.clone(), premise],
            &[
                a.payload(),
                a.special(),
                b.payload(),
                b.special(),
                valid.clone().into(),
            ],
            &[
                "00".into(),
                "11".into(),
                bbits[0].into(),
                bbits[1].into(),
                "false".into(),
            ],
        );
    }
    let wrong_a = f.same_value(a, values[0].0.clone());
    let expected_next = f.same_value(next_a.clone(), update_a);
    let wrong_next = f.not(expected_next);
    for assertions in [
        vec![auxiliary.initial.clone(), wrong_a],
        vec![auxiliary.initial, valid],
        vec![auxiliary.relation, wrong_next],
    ] {
        let query = super::Query::new(&assertions, &[]).unwrap();
        let nodes = query.wire.validate().unwrap();
        for backend in Backend::ALL {
            let answer =
                ffi::native_solve(backend.code(), &nodes, &query.wire.assertions, &[], 30_000)
                    .unwrap();
            assert_eq!(answer.status, 2, "{backend:?}: {}", answer.reason);
        }
    }
}

#[test]
fn rank_order_requires_known_values_and_activated_unsigned_descent() {
    use crate::verification::rank::RankOrder;
    let mut f = Formula::default();
    let mut assertions = Vec::new();
    let mut observations = Vec::new();
    let mut expected = Vec::new();
    // Include equality, increases, zero underflow, the unsigned high bit, and
    // X/Z on either side. The activation input remains a symbolic Boolean.
    let values = [
        f.logic_known(8, 0, false),
        f.logic_known(8, 1, false),
        f.logic_known(8, 128, false),
        f.logic_known(8, 255, false),
        f.logic_x(8, false),
        f.logic_z(8, false),
    ];
    for (i, before_value) in values.iter().enumerate() {
        for (j, after_value) in values.iter().enumerate() {
            let before = f.logic_input(&format!("rank_before_{i}_{j}"), 8, false, true);
            let after = f.logic_input(&format!("rank_after_{i}_{j}"), 8, false, true);
            assertions.push(f.same_value(before.clone(), before_value.clone()));
            assertions.push(f.same_value(after.clone(), after_value.clone()));
            let order = RankOrder::new(&mut f, &before, &after).unwrap();
            for strict in [false, true] {
                let active = f.bool_input(format!("active_{i}_{j}_{strict}"));
                let value = f.boolean(strict);
                assertions.push(f.eq(active.clone(), value));
                observations.push(order.holds(&mut f, active).into());
                expected.push((i < 4 && j < 4 && if strict { j < i } else { j <= i }).to_string());
            }
        }
    }
    check(&assertions, &observations, &expected);

    let unsigned = f.logic_known(8, 1, false);
    let signed = f.logic_known(8, 1, true);
    let wider = f.logic_known(9, 1, false);
    for (before, after) in [
        (&signed, &unsigned),
        (&unsigned, &signed),
        (&unsigned, &wider),
    ] {
        assert!(RankOrder::new(&mut f, before, after).is_err());
    }
}

#[test]
fn typed_boolean_substitution_preserves_mixed_dag_semantics() {
    use std::collections::HashMap;
    let mut f = Formula::default();
    let p = f.bool_input("p".into());
    let x = f.input("x".into(), 8);
    let one = f.bits(8, 1);
    let zero = f.bits(8, 0);
    let value = f.ite(p.clone(), x.clone(), zero);
    let equal = f.eq(value.clone(), one.clone());
    let condition = f.and(p.clone(), equal);
    let erased: Term = condition.clone().into();
    let checked = BoolTerm::try_from(erased).unwrap();
    assert_eq!(condition, checked);
    for enabled in [false, true] {
        let replacements = HashMap::from([
            (p.clone().into(), f.boolean(enabled).into()),
            (x.clone(), one.clone()),
        ]);
        let result: BoolTerm = f
            .substitute(std::slice::from_ref(&condition), &replacements)
            .remove(0);
        let selected: Term = f
            .substitute(std::slice::from_ref(&value), &replacements)
            .remove(0);
        check(
            &[],
            &[result.into(), selected],
            &[
                enabled.to_string(),
                if enabled { "00000001" } else { "00000000" }.into(),
            ],
        );
    }
}

#[test]
fn all_native_operators_match_exhaustive_four_bit_oracles() {
    let mut f = Formula::default();
    let mut assertions = Vec::new();
    let mut observations = Vec::new();
    let mut expected = Vec::new();
    // Inputs constrained independently prevent Formula's constant folding from
    // hiding incorrect native mappings. Width four covers all sign combinations,
    // division by zero, minimum/-1 overflow, and shifts at/beyond the width.
    for x in 0..16i32 {
        for y in 0..16i32 {
            let a = f.input(format!("a_{x}_{y}"), 4);
            let b = f.input(format!("b_{x}_{y}"), 4);
            let ac = f.bits(4, x as u64);
            let bc = f.bits(4, y as u64);
            assertions.extend([f.eq(a.clone(), ac), f.eq(b.clone(), bc)]);
            let sx = if x >= 8 { x - 16 } else { x };
            let sy = if y >= 8 { y - 16 } else { y };
            for (op, value) in [
                ("bvand", x & y),
                ("bvor", x | y),
                ("bvxor", x ^ y),
                ("bvadd", x + y),
                ("bvsub", x - y),
                ("bvmul", x * y),
                ("bvudiv", if y == 0 { 15 } else { x / y }),
                ("bvurem", if y == 0 { x } else { x % y }),
                (
                    "bvsdiv",
                    if sy == 0 {
                        if sx < 0 { 1 } else { -1 }
                    } else {
                        sx / sy
                    },
                ),
                ("bvsrem", if sy == 0 { sx } else { sx % sy }),
                ("bvshl", if y >= 4 { 0 } else { x << y }),
                ("bvlshr", if y >= 4 { 0 } else { x >> y }),
                ("bvashr", sx >> y),
            ] {
                observations.push(f.app(Sort::Bits(4), op, vec![a.clone(), b.clone()]));
                expected.push(format!("{:04b}", value & 15));
            }
            for (op, value) in [
                ("bvult", x < y),
                ("bvule", x <= y),
                ("bvugt", x > y),
                ("bvuge", x >= y),
                ("bvslt", sx < sy),
                ("bvsle", sx <= sy),
                ("bvsgt", sx > sy),
                ("bvsge", sx >= sy),
                ("=", x == y),
            ] {
                observations.push(f.app(Sort::Bool, op, vec![a.clone(), b.clone()]));
                expected.push(value.to_string());
            }
            for (op, value) in [("bvnot", !x), ("bvneg", -x)] {
                observations.push(f.app(Sort::Bits(4), op, vec![a.clone()]));
                expected.push(format!("{:04b}", value & 15));
            }
            observations.extend([
                f.extract(a.clone(), 2, 1),
                f.resize(a.clone(), 9, false),
                f.resize(a.clone(), 9, true),
                f.concat(a, b),
            ]);
            expected.extend([
                format!("{:02b}", (x >> 1) & 3),
                format!("{x:09b}"),
                format!("{:09b}", sx & 511),
                format!("{:08b}", (x << 4) | y),
            ]);
        }
    }
    check(&assertions, &observations, &expected);
}

#[test]
fn boolean_and_bitvector_ite_and_model_completion_preserve_sorts() {
    let mut f = Formula::default();
    let mut assertions = Vec::new();
    let mut observations = Vec::new();
    let mut expected = Vec::new();
    for (i, (a, b)) in [(false, false), (false, true), (true, false), (true, true)]
        .into_iter()
        .enumerate()
    {
        let p = f.bool_input(format!("p{i}"));
        let q = f.bool_input(format!("q{i}"));
        let ac = f.boolean(a);
        let bc = f.boolean(b);
        assertions.extend([f.eq(p.clone(), ac), f.eq(q.clone(), bc)]);
        let nq = f.not(q.clone());
        let one = f.bits(1, 1);
        let zero = f.bits(1, 0);
        observations.extend([
            f.not(p.clone()).into(),
            f.and(p.clone(), q.clone()).into(),
            f.or(p.clone(), q.clone()).into(),
            f.eq(p.clone(), q.clone()).into(),
            f.ite(p.clone(), q, nq).into(),
            f.ite(p, one, zero),
        ]);
        expected.extend([
            (!a).to_string(),
            (a && b).to_string(),
            (a || b).to_string(),
            (a == b).to_string(),
            (if a { b } else { !b }).to_string(),
            if a { "1".into() } else { "0".into() },
        ]);
    }
    check(&assertions, &observations, &expected);
    let free = f.input("unconstrained".into(), 129);
    let query = super::Query::new(&[], &[free.clone(), free]).unwrap();
    let nodes = query.wire.validate().unwrap();
    for backend in Backend::ALL {
        let answer =
            ffi::native_solve(backend.code(), &nodes, &[], &query.wire.observations, 1000).unwrap();
        assert_eq!(answer.status, 1);
        assert_eq!(answer.values.len(), 2);
        assert_eq!(answer.values[0], answer.values[1]);
        assert_eq!(answer.values[0].len(), 129);
        assert!(answer.values[0].bytes().all(|b| b == b'0' || b == b'1'));
    }
}

#[test]
fn malformed_dags_are_rejected_before_native_access() {
    let prefix = vec![
        (Sort::Bits(4), WireNode::Input("a".into())),
        (Sort::Bool, WireNode::Bool(true)),
    ];
    for (sort, node) in [
        (Sort::Bits(0), WireNode::Input("zero".into())),
        (Sort::Bits(4), WireNode::Input("a\0suffix".into())),
        (Sort::Bits(4), WireNode::Input("a".into())),
        (Sort::Bits(4), WireNode::Bits("101".into())),
        (Sort::Bits(4), WireNode::Bits("10xz".into())),
        (
            Sort::Bits(4),
            WireNode::App("bvadd".into(), vec![WireTerm(0)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("bvadd".into(), vec![WireTerm(0), WireTerm(2)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("bvadd".into(), vec![WireTerm(0), WireTerm(1)]),
        ),
        (
            Sort::Bool,
            WireNode::App("bvadd".into(), vec![WireTerm(0), WireTerm(0)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("ite".into(), vec![WireTerm(0), WireTerm(0), WireTerm(0)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("(_ extract 4 1)".into(), vec![WireTerm(0)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("(_ extract 1 2)".into(), vec![WireTerm(0)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("(_ zero_extend 4294967295)".into(), vec![WireTerm(0)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("unsupported".into(), vec![WireTerm(0)]),
        ),
    ] {
        let mut nodes = prefix.clone();
        nodes.push((sort, node));
        assert!(
            WireQuery {
                nodes,
                assertions: vec![],
                observations: vec![2]
            }
            .validate()
            .is_err()
        );
    }
    assert!(
        WireQuery {
            nodes: prefix.clone(),
            assertions: vec![0],
            observations: vec![]
        }
        .validate()
        .is_err()
    );
    assert!(
        WireQuery {
            nodes: prefix,
            assertions: vec![],
            observations: vec![99]
        }
        .validate()
        .is_err()
    );
}

#[test]
fn array_theory_all_backends() {
    let mut f = Formula::default();
    let a = f.array_input("mem".into(), 3, 8);
    let k = f.input("k".into(), 3);
    let j = f.input("j".into(), 3);
    let zero = f.bits(8, 0);
    let init = f.const_array(3, zero);
    let one = f.bits(8, 1);
    let stored = f.store(a.clone(), k.clone(), one);
    let flag = f.bool_input("flag".into());
    let choice = f.ite(flag.clone(), stored.clone(), init.clone());
    let same = f.eq(k, j.clone());
    let read = f.select(choice, j);
    let eq = f.eq(a.clone(), init.clone());
    check(&[same, eq, flag], &[read], &["00000001".into()]);
    let post = f.array_input("post".into(), 3, 8);
    let def = f.eq(post, stored);
    assert_eq!(super::Query::new(&[def], &[]).unwrap().node_count(), 0);
    let key = f.bits(3, 0);
    let read = f.select(a, key.clone());
    let zero = f.bits(8, 0);
    let body = f.eq(read, zero);
    let witness = f.array_input("witness".into(), 3, 8);
    let wr = f.select(witness.clone(), key);
    let one = f.bits(8, 1);
    let nonzero = f.eq(wr, one);
    let constant = f.eq(witness.clone(), init);
    let differs = f.not(constant);
    let entry = f.and(nonzero, differs);
    let q = super::Query::missing_extension(&entry, &body, &[witness]).unwrap();
    for backend in Backend::ALL {
        let a = ffi::native_solve(
            backend.code(),
            &q.wire.validate().unwrap(),
            &q.wire.assertions,
            &[],
            3000,
        )
        .unwrap();
        assert_eq!(a.status, 2, "{backend:?}: {}", a.reason);
    }
}

#[test]
fn invalid_array_wires_are_rejected() {
    let array = Sort::Array {
        index: 3,
        element: 8,
    };
    let base = vec![
        (array, WireNode::Input("a".into())),
        (Sort::Bits(4), WireNode::Bits("0000".into())),
        (Sort::Bits(3), WireNode::Bits("000".into())),
    ];
    for bad in [
        (array, WireNode::ConstArray("0000000x".into())),
        (Sort::Bits(8), WireNode::ConstArray("00000000".into())),
        (array, WireNode::Bits("00000000".into())),
        (
            Sort::Array {
                index: 0,
                element: 8,
            },
            WireNode::Input("b".into()),
        ),
        (
            Sort::Array {
                index: 1,
                element: 16_777_217,
            },
            WireNode::Input("b".into()),
        ),
        (
            Sort::Bits(8),
            WireNode::App("select".into(), vec![WireTerm(0), WireTerm(1)]),
        ),
        (
            Sort::Bits(4),
            WireNode::App("select".into(), vec![WireTerm(0), WireTerm(2)]),
        ),
        (
            array,
            WireNode::App("store".into(), vec![WireTerm(0), WireTerm(2), WireTerm(1)]),
        ),
    ] {
        let mut nodes = base.clone();
        nodes.push(bad);
        assert!(
            WireQuery {
                nodes,
                assertions: vec![],
                observations: vec![]
            }
            .validate()
            .is_err()
        );
    }
    assert!(
        WireQuery {
            nodes: base,
            assertions: vec![],
            observations: vec![0]
        }
        .validate()
        .is_err()
    );
}
