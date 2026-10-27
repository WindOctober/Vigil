//! Run explicitly with `cargo test --release --test formula_benchmark -- --ignored --nocapture`.
use std::time::Instant;
use vigil::solver::Query;
use vigil::symbolic::formula::Formula;

#[test]
#[ignore = "manual expression construction and query packing benchmark"]
fn shared_expression_queries() {
    let start = Instant::now();
    let mut f = Formula::default();
    let x = f.input("x".into(), 32);
    let one = f.bits(32, 1);
    let mut value = x;
    for _ in 0..10_000 {
        let a = f.bv("bvadd", value.clone(), one.clone());
        let b = f.bv("bvadd", value, one.clone());
        assert_eq!(a, b);
        value = a;
    }
    let built = start.elapsed();
    let query_start = Instant::now();
    for _ in 0..20 {
        std::hint::black_box(Query::new(&[], std::slice::from_ref(&value)).unwrap());
    }
    eprintln!(
        "construction={built:?} packing_20={:?}",
        query_start.elapsed()
    );
}
