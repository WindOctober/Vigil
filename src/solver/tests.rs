//! Independent finite-domain oracles for the native Bool / bit-vector boundary.
use super::{Backend, native::ffi, query::WireQuery};
use crate::symbolic::formula::{Formula, Node, Sort, Term};

fn check(formula: &Formula, assertions: &[Term], observations: &[Term], expected: &[String]) {
    let query = super::Query::new(formula, assertions, observations).unwrap();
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
            assertions.extend([f.eq(a, ac), f.eq(b, bc)]);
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
                observations.push(f.app(Sort::Bits(4), op, vec![a, b]));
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
                observations.push(f.app(Sort::Bool, op, vec![a, b]));
                expected.push(value.to_string());
            }
            for (op, value) in [("bvnot", !x), ("bvneg", -x)] {
                observations.push(f.app(Sort::Bits(4), op, vec![a]));
                expected.push(format!("{:04b}", value & 15));
            }
            observations.extend([
                f.extract(a, 2, 1),
                f.resize(a, 9, false),
                f.resize(a, 9, true),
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
    check(&f, &assertions, &observations, &expected);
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
        let p = Term(f.nodes.len());
        f.nodes.push((Sort::Bool, Node::Input(format!("p{i}"))));
        let q = Term(f.nodes.len());
        f.nodes.push((Sort::Bool, Node::Input(format!("q{i}"))));
        let ac = f.boolean(a);
        let bc = f.boolean(b);
        assertions.extend([f.eq(p, ac), f.eq(q, bc)]);
        let nq = f.not(q);
        let one = f.bits(1, 1);
        let zero = f.bits(1, 0);
        observations.extend([
            f.not(p),
            f.and(p, q),
            f.or(p, q),
            f.eq(p, q),
            f.ite(p, q, nq),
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
    check(&f, &assertions, &observations, &expected);
    let free = f.input("unconstrained".into(), 129);
    let query = super::Query::new(&f, &[], &[free, free]).unwrap();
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
        (Sort::Bits(4), Node::Input("a".into())),
        (Sort::Bool, Node::Bool(true)),
    ];
    for (sort, node) in [
        (Sort::Bits(0), Node::Input("zero".into())),
        (Sort::Bits(4), Node::Input("a\0suffix".into())),
        (Sort::Bits(4), Node::Input("a".into())),
        (Sort::Bits(4), Node::Bits("101".into())),
        (Sort::Bits(4), Node::Bits("10xz".into())),
        (Sort::Bits(4), Node::App("bvadd".into(), vec![Term(0)])),
        (
            Sort::Bits(4),
            Node::App("bvadd".into(), vec![Term(0), Term(2)]),
        ),
        (
            Sort::Bits(4),
            Node::App("bvadd".into(), vec![Term(0), Term(1)]),
        ),
        (
            Sort::Bool,
            Node::App("bvadd".into(), vec![Term(0), Term(0)]),
        ),
        (
            Sort::Bits(4),
            Node::App("ite".into(), vec![Term(0), Term(0), Term(0)]),
        ),
        (
            Sort::Bits(4),
            Node::App("(_ extract 4 1)".into(), vec![Term(0)]),
        ),
        (
            Sort::Bits(4),
            Node::App("(_ extract 1 2)".into(), vec![Term(0)]),
        ),
        (
            Sort::Bits(4),
            Node::App("(_ zero_extend 4294967295)".into(), vec![Term(0)]),
        ),
        (
            Sort::Bits(4),
            Node::App("unsupported".into(), vec![Term(0)]),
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
