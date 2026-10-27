use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;

fn check(query: &Query, status: Status, model: &[ModelValue]) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let answer = Portfolio::new(config).unwrap().check(query).unwrap();
        assert_eq!(answer.status, status, "{backend:?}: {answer:?}");
        assert_eq!(answer.model, model, "{backend:?}");
    }
}

#[test]
fn foreign_constants_and_clone_branches_keep_their_actual_meanings() {
    let mut a = Formula::default();
    let mut b = a.clone();
    let local_false = a.boolean(false);
    let foreign_true = b.boolean(true);
    assert_ne!(local_false, foreign_true);
    let unequal = a.eq(local_false.clone(), foreign_true.clone());
    let not_equal = a.not(unequal);
    let query = Query::new(
        &[foreign_true.clone(), not_equal],
        std::slice::from_ref(&local_false),
    )
    .unwrap();
    check(&query, Status::Sat, &[ModelValue::Bool(false)]);
    check(
        &Query::new(&[foreign_true, local_false], &[]).unwrap(),
        Status::Unsat,
        &[],
    );
    let mut independent = Formula::default();
    let independent_true = independent.boolean(true);
    check(
        &Query::new(&[independent_true], &[]).unwrap(),
        Status::Sat,
        &[],
    );
}

#[test]
fn independent_symbols_are_distinct_while_cloned_contexts_share_symbols() {
    let mut a = Formula::default();
    let mut b = Formula::default();
    let x = a.input("x".into(), 4);
    let y = b.input("x".into(), 4);
    assert_ne!(x, y);
    let mut shared = a.clone();
    assert_eq!(x, shared.input("x".into(), 4));
    let zero = a.bits(4, 0);
    let one = a.bits(4, 1);
    let x_zero = a.eq(x.clone(), zero);
    let y_one = a.eq(y.clone(), one.clone());
    let different = a.eq(x.clone(), y.clone());
    let different = a.not(different);
    let query = Query::new(&[x_zero.clone(), y_one, different], &[x.clone(), y]).unwrap();
    check(
        &query,
        Status::Sat,
        &[
            ModelValue::Bits("0000".into()),
            ModelValue::Bits("0001".into()),
        ],
    );
    let shared_x = shared.input("x".into(), 4);
    let x_one = shared.eq(shared_x, one);
    check(
        &Query::new(&[x_zero, x_one], &[]).unwrap(),
        Status::Unsat,
        &[],
    );
}

#[test]
fn terms_outlive_builders_and_can_be_packed_on_another_thread() {
    let expression = {
        let mut f = Formula::default();
        let x = f.input("x".into(), 8);
        let one = f.bits(8, 1);
        let sum = f.bv("bvadd", x.clone(), one.clone());
        assert_eq!(sum, f.bv("bvadd", x.clone(), one));
        let max = f.bits(8, 255);
        (f.eq(x, max), sum)
    };
    let query = std::thread::spawn(move || Query::new(&[expression.0], &[expression.1]).unwrap())
        .join()
        .unwrap();
    check(&query, Status::Sat, &[ModelValue::Bits("00000000".into())]);
}

#[test]
fn conflicting_sorts_cannot_alias_one_symbol() {
    let mut f = Formula::default();
    let narrow = f.input("x".into(), 4);
    let wide = f.input("x".into(), 8);
    assert!(Query::new(&[], &[narrow, wide]).is_err());
}
