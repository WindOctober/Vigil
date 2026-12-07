use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};
use vigil::vir::*;

#[test]
fn integral_power_folds_at_base_width_with_self_determined_exponent() {
    let mut f = Formula::default();
    for (base, exponent, width, exp_signed, expected) in [
        (2, 0, 32, false, 1),
        (2, 1, 32, false, 2),
        (3, 6, 8, false, 217), // 729 modulo 256
        (0, 0, 8, true, 1),
        (0xfe, 3, 8, false, 248),
        (0xff, 5, 8, true, 255), // 3'sb101 is -3; (-1)**(-3) is -1
        (0xff, 6, 8, true, 1),
        (2, 7, 8, true, 0),
        (1, 7, 8, true, 1),
    ] {
        let a = f.logic_known(width, base, true);
        let b = f.logic_known(3, exponent, exp_signed);
        assert_eq!(
            f.binary_logic(BinaryOp::Power, a, b).unwrap(),
            f.logic_known(width, expected, true)
        );
    }
    let minus_one = f.logic_known(8, 255, true);
    for a in [f.logic_known(4, 0, false), f.logic_z(4, false)] {
        assert_eq!(
            f.binary_logic(BinaryOp::Power, a, minus_one.clone())
                .unwrap(),
            f.logic_x(4, false)
        );
    }
    let wide = f
        .logic_constant(
            &BitVector {
                width: BitWidth(72),
                value: vec![0, 64],
                x_mask: vec![0; 2],
                z_mask: vec![0; 2],
            },
            &VirType::Integral {
                width: BitWidth(72),
                signed: false,
                four_state: true,
            },
        )
        .unwrap();
    let two = f.logic_known(72, 2, false);
    let seventy = f.logic_known(8, 70, false);
    assert_eq!(
        f.binary_logic(BinaryOp::Power, two.clone(), seventy)
            .unwrap(),
        wide
    );
    assert_eq!(
        f.binary_logic(BinaryOp::Power, two.clone(), wide).unwrap(),
        f.logic_known(72, 0, false)
    );
    let dynamic = f.logic_input("exponent", 8, false, false);
    assert!(f.binary_logic(BinaryOp::Power, two, dynamic).is_err());
}

#[test]
fn four_state_conversions_selections_and_equality_remain_distinct() {
    let mut f = Formula::default();
    let ty = VirType::Integral {
        width: BitWidth(4),
        signed: false,
        four_state: true,
    };
    // 4'b1xz0; the VIR and symbolic encodings must agree bit for bit.
    let constant = BitVector {
        width: BitWidth(4),
        value: vec![8],
        x_mask: vec![4],
        z_mask: vec![2],
    };
    let value = f.logic_constant(&constant, &ty).unwrap();
    let expected_payload = f.bits(4, 10);
    let expected_special = f.bits(4, 6);
    let mut checks = vec![
        f.eq(value.payload(), expected_payload),
        f.eq(value.special(), expected_special),
        f.is_true(value.clone()),
    ];
    let two_state = VirType::Integral {
        width: BitWidth(8),
        signed: false,
        four_state: false,
    };
    let cast = f.cast_logic(value.clone(), &two_state).unwrap();
    let eight = f.logic_known(8, 8, false);
    checks.push(f.same_value(cast, eight));
    let high = f.logic_extract(value.clone(), 3, 2);
    let low = f.logic_extract(value.clone(), 1, 0);
    let joined = f.logic_concat(high, low);
    checks.push(f.same_value(joined, value));
    let signed = f.logic_known(4, 8, true);
    let extended = f.cast_logic(signed, &two_state).unwrap();
    let expected = f.logic_known(8, 248, false);
    checks.push(f.same_value(extended, expected));
    let z = f.logic_z(1, false);
    let x = f.logic_x(1, false);
    let one = f.logic_known(1, 1, false);
    let zero = f.logic_known(1, 0, false);
    for (op, left, right, expected) in [
        (BinaryOp::Equal, z.clone(), z.clone(), x.clone()),
        (BinaryOp::CaseEqual, z.clone(), z.clone(), one.clone()),
        (BinaryOp::CaseEqual, z.clone(), x.clone(), zero.clone()),
        (BinaryOp::WildcardEqual, zero.clone(), z.clone(), one),
        (BinaryOp::WildcardEqual, z, zero, x),
    ] {
        let actual = f.binary_logic(op, left, right).unwrap();
        checks.push(f.same_value(actual, expected));
    }
    let mut correct = f.boolean(true);
    for check in checks {
        correct = f.and(correct, check);
    }
    prove(&f, &[], correct);
}

fn prove(f: &Formula, premises: &[BoolTerm], conclusion: BoolTerm) {
    let mut f = f.clone();
    let negated = f.not(conclusion);
    let mut counterexample = premises.to_vec();
    counterexample.push(negated);
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let portfolio = Portfolio::new(config).unwrap();
        // Non-vacuity is checked independently on every backend.
        for (assertions, expected) in [
            (premises, Status::Sat),
            (counterexample.as_slice(), Status::Unsat),
        ] {
            let answer = portfolio
                .check(&Query::new(assertions, &[]).unwrap())
                .unwrap();
            assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
        }
    }
}

#[test]
fn four_state_truth_tables_and_unknown_conditional_merge() {
    let mut f = Formula::default();
    let values = [
        f.logic_known(1, 0, false),
        f.logic_known(1, 1, false),
        f.logic_x(1, false),
        f.logic_z(1, false),
    ];
    let mut correct = f.boolean(true);
    let and = [[0, 0, 0, 0], [0, 1, 2, 2], [0, 2, 2, 2], [0, 2, 2, 2]];
    let or = [[0, 1, 2, 2], [1, 1, 1, 1], [2, 1, 2, 2], [2, 1, 2, 2]];
    for (i, a) in values.clone().iter().enumerate() {
        let truth = f.is_true(a.clone());
        let expected = f.boolean(i == 1);
        let eq = f.eq(truth, expected);
        correct = f.and(correct, eq);
        for (j, b) in values.iter().enumerate() {
            for (op, expected) in [
                (BinaryOp::BitAnd, and[i][j]),
                (BinaryOp::BitOr, or[i][j]),
                (BinaryOp::BitXor, if i > 1 || j > 1 { 2 } else { i ^ j }),
            ] {
                let actual = f.binary_logic(op, a.clone(), b.clone()).unwrap();
                let eq = f.same_value(actual, values[expected].clone());
                correct = f.and(correct, eq);
            }
            for c in &values {
                let actual = f.conditional(c.clone(), a.clone(), b.clone());
                let expected = if c == &values[0] {
                    b.clone()
                } else if c == &values[1] || (i == j && i < 2) {
                    a.clone()
                } else {
                    values[2].clone()
                };
                let eq = f.same_value(actual, expected);
                correct = f.and(correct, eq);
            }
            let case = f
                .binary_logic(BinaryOp::CaseEqual, a.clone(), b.clone())
                .unwrap();
            let eq = f.same_value(case, values[usize::from(i == j)].clone());
            correct = f.and(correct, eq);
        }
    }
    prove(&f, &[], correct);
}

#[test]
fn symbolic_four_state_identities_and_wide_shift_counts() {
    let mut f = Formula::default();
    let a = f.logic_input("a", 8, false, true);
    let zero = f.logic_known(8, 0, false);
    let ones = f.logic_known(8, 255, false);
    let and = f
        .binary_logic(BinaryOp::BitAnd, a.clone(), zero.clone())
        .unwrap();
    let or = f
        .binary_logic(BinaryOp::BitOr, a.clone(), ones.clone())
        .unwrap();
    let eq1 = f.same_value(and, zero.clone());
    let eq2 = f.same_value(or, ones);
    let identity = f.and(eq1, eq2);
    prove(&f, &[], identity);
    let shift = f.logic_known(32, 256, false);
    let shifted = f
        .binary_logic(BinaryOp::LogicalShiftRight, a.clone(), shift)
        .unwrap();
    let eq = f.same_value(shifted, zero.clone());
    prove(&f, &[], eq);
    let x = f.logic_x(8, false);
    let div = f.binary_logic(BinaryOp::Divide, a, zero).unwrap();
    let eq = f.same_value(div, x);
    prove(&f, &[], eq);
}

#[test]
fn predicate_complements_do_not_become_four_state_logical_negation() {
    let mut f = Formula::default();
    let input = f.logic_input("condition", 1, false, true);
    let holds: BoolTerm = f.is_true(input.clone());
    let complement = f.not(holds.clone());
    let sv_not = f.unary_logic(UnaryOp::Not, input.clone()).unwrap();
    let sv_not_holds = f.is_true(sv_not.clone());
    let known = f.is_known(sv_not);
    let one = f.bits(8, 1);
    let zero = f.bits(8, 0);
    let selected = f.ite(holds.clone(), one, zero);
    for (value, expected) in [
        (f.logic_known(1, 0, false), [false, true, true, true]),
        (f.logic_known(1, 1, false), [true, false, false, true]),
        (f.logic_x(1, false), [false, true, false, false]),
        (f.logic_z(1, false), [false, true, false, false]),
    ] {
        let premise = f.same_value(input.clone(), value);
        let query = Query::new(
            &[premise],
            &[
                holds.clone().into(),
                complement.clone().into(),
                sv_not_holds.clone().into(),
                known.clone().into(),
                selected.clone(),
            ],
        )
        .unwrap();
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let answer = Portfolio::new(config).unwrap().check(&query).unwrap();
            assert_eq!(answer.status, Status::Sat, "{backend:?}: {answer:?}");
            let mut values: Vec<_> = expected.into_iter().map(ModelValue::Bool).collect();
            values.push(ModelValue::Bits(
                if expected[0] { "00000001" } else { "00000000" }.into(),
            ));
            assert_eq!(answer.model, values, "{backend:?}");
        }
    }
}
