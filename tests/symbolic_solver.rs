use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;

#[test]
fn mixed_signedness_survives_nested_comparisons_shifts_and_extensions() {
    use vigil::vir::{BinaryOp::*, BitWidth, VirType};
    let mut f = Formula::default();
    let mut assertions = Vec::new();
    let mut observations = Vec::new();
    let mut expected = Vec::new();
    let wide_unsigned = VirType::Integral {
        width: BitWidth(8),
        signed: false,
        four_state: true,
    };
    let mut case = 0;
    for (left_signed, right_signed) in [(true, false), (false, true), (true, true), (false, false)]
    {
        for (op, x, y) in [
            (Add, 15, 0),
            (Subtract, 15, 0),
            (Multiply, 15, 1),
            (Divide, 15, 1),
            (Modulo, 8, 15),
            (BitAnd, 15, 15),
            (BitOr, 15, 0),
            (BitXor, 15, 0),
            (BitXnor, 15, 15),
        ] {
            for (x, y, a_signed, b_signed) in [
                (x, y, left_signed, right_signed),
                (y, x, right_signed, left_signed),
            ] {
                let a = f.logic_input(&format!("a{case}"), 4, a_signed, false);
                let b = f.logic_input(&format!("b{case}"), 4, b_signed, false);
                let av = f.logic_known(4, x, a_signed);
                let bv = f.logic_known(4, y, b_signed);
                assertions.extend([f.same_value(a.clone(), av), f.same_value(b.clone(), bv)]);
                let signed = a_signed && b_signed;
                let integer = |bits: u64| {
                    if signed && bits >= 8 {
                        bits as i64 - 16
                    } else {
                        bits as i64
                    }
                };
                let (xi, yi) = (integer(x), integer(y));
                let bits = (match op {
                    Add => xi + yi,
                    Subtract => xi - yi,
                    Multiply => xi * yi,
                    Divide => xi / yi,
                    Modulo => xi % yi,
                    BitAnd => xi & yi,
                    BitOr => xi | yi,
                    BitXor => xi ^ yi,
                    BitXnor => !(xi ^ yi),
                    _ => unreachable!(),
                } & 15) as u64;
                let value = integer(bits);
                let r = f.binary_logic(op, a, b).unwrap();
                let one = f.logic_known(4, 1, true);
                let less = f.binary_logic(Less, r.clone(), one.clone()).unwrap();
                let shifted = f
                    .binary_logic(ArithmeticShiftRight, r.clone(), one)
                    .unwrap();
                let extended = f.cast_logic(r.clone(), &wide_unsigned).unwrap();
                for (actual, bits, width) in [
                    (r, bits, 4),
                    (less, u64::from(value < 1), 1),
                    (shifted, ((value >> 1) & 15) as u64, 4),
                    (extended, (value & 255) as u64, 8),
                ] {
                    observations.extend([actual.payload(), actual.special()]);
                    expected.extend([
                        ModelValue::Bits(format!("{bits:0width$b}")),
                        ModelValue::Bits("0".repeat(width)),
                    ]);
                }
                case += 1;
            }
        }
    }
    let query = Query::new(&assertions, &observations).unwrap();
    for backend in Backend::ALL {
        let mut config = config();
        config.backends = vec![backend];
        let answer = Portfolio::new(config).unwrap().check(&query).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        for (index, (actual, expected)) in answer.model.iter().zip(&expected).enumerate() {
            assert_eq!(
                actual,
                expected,
                "{backend:?}: case {}, observation {}",
                index / 8,
                index % 8
            );
        }
        assert_eq!(answer.model.len(), expected.len());
    }
}

#[test]
fn shifts_keep_left_signedness_and_mixed_unknown_results_zero_extend() {
    use vigil::vir::{BinaryOp::*, BitWidth, VirType};
    let mut f = Formula::default();
    let wide = VirType::Integral {
        width: BitWidth(8),
        signed: false,
        four_state: true,
    };
    let mut observations = Vec::new();
    let mut expected = Vec::new();
    for signed in [false, true] {
        for count_signed in [false, true] {
            let a = f.logic_known(4, 15, signed);
            let count = f.logic_known(4, 1, count_signed);
            for (op, bits) in [
                (LogicalShiftLeft, 14),
                (ArithmeticShiftLeft, 14),
                (LogicalShiftRight, 7),
                (ArithmeticShiftRight, if signed { 15 } else { 7 }),
            ] {
                let r = f.binary_logic(op, a.clone(), count.clone()).unwrap();
                let wide_r = f.cast_logic(r, &wide).unwrap();
                observations.extend([wide_r.payload(), wide_r.special()]);
                let extended = if signed && bits >= 8 {
                    bits | 240
                } else {
                    bits
                };
                expected.extend([
                    ModelValue::Bits(format!("{extended:08b}")),
                    ModelValue::Bits("00000000".into()),
                ]);
            }
        }
    }
    for (a_signed, b_signed) in [(true, false), (false, true)] {
        let a = f.logic_x(4, a_signed);
        let b = f.logic_x(4, b_signed);
        for op in [
            Add, Subtract, Multiply, Divide, Modulo, BitAnd, BitOr, BitXor, BitXnor,
        ] {
            let r = f.binary_logic(op, a.clone(), b.clone()).unwrap();
            let r = f.cast_logic(r, &wide).unwrap();
            observations.extend([r.payload(), r.special()]);
            expected.extend([
                ModelValue::Bits("00000000".into()),
                ModelValue::Bits("00001111".into()),
            ]);
        }
    }
    let query = Query::new(&[], &observations).unwrap();
    for backend in Backend::ALL {
        let mut config = config();
        config.backends = vec![backend];
        let answer = Portfolio::new(config).unwrap().check(&query).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        assert_eq!(answer.model, expected, "{backend:?}");
    }
}

fn config() -> Config {
    Config::new(env!("CARGO_BIN_EXE_vigil"))
}

#[test]
fn signed_arithmetic_and_comparisons_match_host_integer_oracles() {
    use vigil::vir::BinaryOp::*;
    for signed in [false, true] {
        for (x, y) in [(253u64, 2u64), (128, 255), (15, 3)] {
            let mut f = Formula::default();
            let a = f.logic_input("a", 8, signed, false);
            let b = f.logic_input("b", 8, signed, false);
            let av = f.logic_known(8, x, signed);
            let bv = f.logic_known(8, y, signed);
            let assertions = [f.same_value(a.clone(), av), f.same_value(b.clone(), bv)];
            let xi = if signed {
                x as u8 as i8 as i64
            } else {
                x as i64
            };
            let yi = if signed {
                y as u8 as i8 as i64
            } else {
                y as i64
            };
            let mut observations = Vec::new();
            let mut expected = Vec::new();
            for (op, result, width) in [
                (Add, xi + yi, 8),
                (Subtract, xi - yi, 8),
                (Multiply, xi * yi, 8),
                (Divide, xi / yi, 8),
                (Modulo, xi % yi, 8),
                (Less, i64::from(xi < yi), 1),
                (LessEqual, i64::from(xi <= yi), 1),
                (Greater, i64::from(xi > yi), 1),
                (GreaterEqual, i64::from(xi >= yi), 1),
            ] {
                let value = f.binary_logic(op, a.clone(), b.clone()).unwrap();
                observations.extend([value.payload(), value.special()]);
                expected.push(ModelValue::Bits(format!(
                    "{:0width$b}",
                    result as u64 & ((1 << width) - 1)
                )));
                expected.push(ModelValue::Bits("0".repeat(width)));
            }
            let query = Query::new(&assertions, &observations).unwrap();
            for backend in Backend::ALL {
                let mut config = config();
                config.backends = vec![backend];
                let answer = Portfolio::new(config).unwrap().check(&query).unwrap();
                assert_eq!(answer.status, Status::Sat, "{answer:?}");
                assert_eq!(
                    answer.model, expected,
                    "{backend:?}: signed={signed} a={xi} b={yi}"
                );
            }
        }
    }
}
