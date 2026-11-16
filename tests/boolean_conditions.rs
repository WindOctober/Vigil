use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};
use vigil::vir::UnaryOp;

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
