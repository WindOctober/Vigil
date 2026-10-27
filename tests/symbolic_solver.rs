use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;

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
            let assertions = [f.same_value(a, av), f.same_value(b, bv)];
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
                let value = f.binary_logic(op, a, b).unwrap();
                observations.extend([value.payload(), value.special()]);
                expected.push(ModelValue::Bits(format!(
                    "{:0width$b}",
                    result as u64 & ((1 << width) - 1)
                )));
                expected.push(ModelValue::Bits("0".repeat(width)));
            }
            let query = Query::new(&f, &assertions, &observations).unwrap();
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
