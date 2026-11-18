use std::collections::BTreeMap;
use std::time::Duration;
use vigil::ffi::CompileRequest;
use vigil::frontend;
use vigil::logic::{
    cancellation::CancellationEvent,
    ltl::{Binary as B, Ltl, Unary as U},
    source::SourceContract,
    spot::Spot,
};
use vigil::solver::{Config, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;
use vigil::vir::{Design, ExprKind, PropertyKind};

fn load(text: &str) -> (Design, SourceContract) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dut.sv");
    std::fs::write(
        &path,
        format!("module dut(input logic clk, rst, p, q); {text} endmodule"),
    )
    .unwrap();
    let design = frontend::lower(&CompileRequest {
        source_files: vec![path.to_string_lossy().into_owned()],
        top_modules: vec!["dut".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    })
    .unwrap()
    .design;
    let id = design
        .properties()
        .iter()
        .find(|p| p.kind == PropertyKind::Assert)
        .unwrap()
        .id;
    let contract = SourceContract::read(&design, id).unwrap();
    (design, contract)
}

fn source(body: &str) -> (Design, SourceContract) {
    load(&format!(
        "P: assert property (@(posedge clk) disable iff (rst) {body});"
    ))
}

fn spot() -> Spot {
    Spot {
        executable: std::env::var_os("VIGIL_SPOT_BIN").unwrap().into(),
        timeout: Duration::from_secs(30),
    }
}

fn solver() -> Portfolio {
    Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap()
}

fn named(formula: &Ltl, design: &Design, source: &SourceContract) -> Ltl {
    let mut names: BTreeMap<_, _> = source
        .atoms
        .iter()
        .map(|(name, id)| {
            let ExprKind::Signal(signal) = design.expression(*id).kind else {
                panic!("expected signal")
            };
            (name.clone(), Ltl::Atom(design.signal(signal).name.clone()))
        })
        .collect();
    for c in &source.cancellations {
        names.insert(c.disabled.clone(), Ltl::Atom("d".into()));
        if let Some(interrupted) = &c.interrupted {
            names.insert(interrupted.clone(), Ltl::Atom("c".into()));
        }
    }
    formula.substitute(&names)
}

/// Independent fixed-point LTL evaluator on a finite stem with a constant tail.
/// State bits are p, q, current-disable, cancellation-since-previous-sample.
fn eval(f: &Ltl, states: &[u8]) -> Vec<bool> {
    let n = states.len();
    let next = |i: usize| (i + 1).min(n - 1);
    let fix = |seed: bool, a: &[bool], b: &[bool], release: bool| {
        let mut v = vec![seed; n];
        loop {
            let w: Vec<_> = (0..n)
                .map(|i| {
                    if release {
                        b[i] && (a[i] || v[next(i)])
                    } else {
                        b[i] || (a[i] && v[next(i)])
                    }
                })
                .collect();
            if w == v {
                return v;
            }
            v = w;
        }
    };
    match f {
        Ltl::Constant(v) => vec![*v; n],
        Ltl::Atom(name) => {
            let bit = match name.as_str() {
                "p" => 1,
                "q" => 2,
                "d" => 4,
                "c" => 8,
                _ => panic!("{name}"),
            };
            states.iter().map(|s| s & bit != 0).collect()
        }
        Ltl::Unary(op, a) => {
            let a = eval(a, states);
            match op {
                U::Not => a.iter().map(|v| !v).collect(),
                U::Next => (0..n).map(|i| a[next(i)]).collect(),
                U::Eventually => fix(false, &vec![true; n], &a, false),
                U::Always => fix(true, &vec![false; n], &a, true),
                _ => panic!("unexpected past operator"),
            }
        }
        Ltl::Binary(op, a, b) => {
            let (a, b) = (eval(a, states), eval(b, states));
            match op {
                B::And => a.iter().zip(b).map(|(a, b)| *a && b).collect(),
                B::Or => a.iter().zip(b).map(|(a, b)| *a || b).collect(),
                B::Until => fix(false, &a, &b, false),
                B::Release => fix(true, &a, &b, true),
                _ => panic!("unexpected past operator"),
            }
        }
    }
}

/// Execute one positive property until a known cancellation boundary. Failed
/// Boolean checks stay failed; every still-pending residual is canceled. Unlike
/// the compiler, this interpreter consumes samples instead of rewriting LTL.
fn until_cancel(f: &Ltl, states: &[u8], i: usize, end: usize) -> bool {
    if i == end {
        return true;
    }
    match f {
        Ltl::Constant(_) | Ltl::Atom(_) | Ltl::Unary(U::Not, _) => eval(f, states)[i],
        Ltl::Unary(U::Next, a) => until_cancel(a, states, i + 1, end),
        Ltl::Unary(U::Eventually, a) => {
            until_cancel(a, states, i, end) || until_cancel(f, states, i + 1, end)
        }
        Ltl::Unary(U::Always, a) => {
            until_cancel(a, states, i, end) && until_cancel(f, states, i + 1, end)
        }
        Ltl::Binary(B::And, a, b) => {
            until_cancel(a, states, i, end) && until_cancel(b, states, i, end)
        }
        Ltl::Binary(B::Or, a, b) => {
            until_cancel(a, states, i, end) || until_cancel(b, states, i, end)
        }
        Ltl::Binary(B::Until, a, b) => {
            until_cancel(b, states, i, end)
                || (until_cancel(a, states, i, end) && until_cancel(f, states, i + 1, end))
        }
        _ => panic!("outside positive property fragment"),
    }
}

#[test]
fn response_attempts_distinguish_old_pulses_new_requests_and_strict_delay() {
    for (body, strict) in [
        ("p |-> s_eventually q", false),
        ("p |=> s_eventually q", true),
    ] {
        let (design, source) = source(body);
        let formula = named(&source.contract.target, &design, &source);
        // Exhaust all three-sample stems followed by the final sample forever.
        for bits in 0..4096u32 {
            let states: Vec<_> = (0..3).map(|i| ((bits >> (4 * i)) & 15) as u8).collect();
            if states.iter().any(|s| s & 4 != 0 && s & 8 == 0) {
                continue;
            }
            let expected = (0..3).all(|i| {
                let s = states[i];
                s & 4 != 0
                    || s & 1 == 0
                    || (!strict && s & 2 != 0)
                    || ((i + 1)..=3).any(|j| states[j.min(2)] & (8 | 2) != 0)
            });
            assert_eq!(eval(&formula, &states)[0], expected, "{body}: {states:?}");
        }
        // A pulse before the new request cannot excuse its missing response.
        assert!(!eval(&formula, &[0, 1 | 8, 0])[0]);
        // A pulse after the request cancels it even with reset low at all samples.
        assert!(eval(&formula, &[1, 8, 0])[0]);
        // Cancellation does not excuse a later request after reset release.
        assert!(!eval(&formula, &[1, 4 | 8, 1])[0]);
    }
}

#[test]
fn cancellation_does_not_repair_an_already_failed_attempt() {
    let (design, source) = source("p |=> q");
    let formula = named(&source.contract.target, &design, &source);
    assert!(!eval(&formula, &[1, 0, 4 | 8])[0]);
    assert!(eval(&formula, &[1, 8, 0])[0]);
    assert!(eval(&formula, &[1, 4 | 8, 0])[0]);

    let (design, source) = load(
        "default clocking @(posedge clk); endclocking default disable iff (rst); P: assert property (p |=> q);",
    );
    let default = named(&source.contract.target, &design, &source);
    assert_eq!(
        spot()
            .check(&formula.equivalent(default).negated())
            .unwrap(),
        Status::Unsat
    );
}

#[test]
fn temporal_cancellation_keeps_failure_timing_and_no_abort_semantics() {
    let spot = spot();
    for (body, original) in [
        ("always p", "G p"),
        ("p s_until q", "p U q"),
        ("p until q", "(p U q) | G p"),
        ("s_eventually (p and s_nexttime q)", "F (p & X q)"),
        ("(s_eventually p) and (always q)", "F p & G q"),
        ("always s_eventually p", "G F p"),
        ("s_eventually always p", "F G p"),
    ] {
        let (design, source) = source(body);
        let formula = named(&source.contract.target, &design, &source);
        let original: Ltl = original.parse().unwrap();
        for bits in 0..4096u32 {
            let states: Vec<_> = (0..3).map(|i| ((bits >> (4 * i)) & 15) as u8).collect();
            if states.iter().any(|s| s & 4 != 0 && s & 8 == 0) {
                continue;
            }
            let ordinary = eval(&original, &states);
            let expected = (0..3).all(|i| {
                states[i] & 4 != 0 || {
                    match ((i + 1)..=3).find(|j| states[(*j).min(2)] & 8 != 0) {
                        Some(end) => until_cancel(&original, &states, i, end),
                        None => ordinary[i],
                    }
                }
            });
            assert_eq!(eval(&formula, &states)[0], expected, "{body}, {states:?}");
        }
        let no_cancel = formula.substitute(&BTreeMap::from([
            ("c".into(), Ltl::Constant(false)),
            ("d".into(), Ltl::Constant(false)),
        ]));
        assert_eq!(
            spot.check(
                &no_cancel
                    .equivalent(Ltl::unary(U::Always, original))
                    .negated()
            )
            .unwrap(),
            Status::Unsat,
            "{body}"
        );
    }
    let (design, source) = source("(s_eventually p) and (always q)");
    let formula = named(&source.contract.target, &design, &source);
    assert!(eval(&formula, &[2, 4 | 8])[0]);
    assert!(!eval(&formula, &[0, 4 | 8])[0]);
}

#[test]
fn host_observations_accumulate_pulses_and_clear_only_after_sampling() {
    let (_, source) = source("p |-> s_eventually q");
    let c = &source.cancellations[0];
    let mut f = Formula::default();
    let before = f.bool_input("cancel_before".into());
    let after = f.bool_input("cancel_after".into());
    let slots = BTreeMap::from([(c.condition, (before.clone(), after.clone()))]);
    let sample = f.bool_input("sample".into());
    let now = f.bool_input("now".into());
    let pulse = f.bool_input("pulse".into());
    let events = BTreeMap::from([(
        c.condition,
        CancellationEvent {
            disabled: now.clone(),
            occurred: pulse.clone(),
        },
    )]);
    let values = source
        .atoms
        .values()
        .map(|id| (*id, f.boolean(false)))
        .collect();
    let observation = source
        .observe(&mut f, sample.clone(), &values, &events, &slots)
        .unwrap();
    let accumulated = f.or(before.clone(), pulse.clone());
    let accumulated = f.or(accumulated, now.clone());
    let emitted = f.eq(
        observation.atoms[c.interrupted.as_ref().unwrap()].clone(),
        accumulated.clone(),
    );
    let clear = f.boolean(false);
    let update = f.ite(sample.clone(), clear, accumulated);
    let correct = f.eq(after.clone(), update);
    let correct = f.and(correct, emitted);
    let bad = f.not(correct);
    let solver = solver();
    assert_eq!(
        solver
            .check(&Query::new(&[observation.relation.clone(), bad], &[]).unwrap())
            .unwrap()
            .status,
        Status::Unsat
    );
    // A pulse is visible at the sampling point even though the stored next flag
    // is already cleared. Check satisfiability as well as exclusion of bad values.
    let no_current_reset = f.not(now);
    let cleared = f.not(after);
    assert_eq!(
        solver
            .check(
                &Query::new(
                    &[
                        observation.initial,
                        observation.relation,
                        sample,
                        pulse,
                        no_current_reset,
                        observation.atoms[c.interrupted.as_ref().unwrap()].clone(),
                        cleared
                    ],
                    &[]
                )
                .unwrap()
            )
            .unwrap()
            .status,
        Status::Sat
    );
    let sample = f.boolean(true);
    assert!(
        source
            .observe(&mut f, sample, &values, &BTreeMap::new(), &slots)
            .is_err()
    );
}
