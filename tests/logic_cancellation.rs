use std::collections::BTreeMap;
use std::time::Duration;
use vigil::ffi::CompileRequest;
use vigil::frontend;
use vigil::logic::{
    cancellation::CancellationEvent,
    ltl::{Binary as B, Ltl, Unary as U},
    reduction::{self, Proposal},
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

#[test]
fn goto_gap_is_sv_negation_not_complement_of_a_failed_test() {
    let (_, source) = load("P: assert property (@(posedge clk) strong(p[->1] ##1 q));");
    let mut f = Formula::default();
    let t = f.boolean(true);
    for (input, pos, gap) in [
        (f.logic_known(1, 0, false), false, true),
        (f.logic_known(1, 1, false), true, false),
        (f.logic_x(1, false), false, false),
        (f.logic_z(1, false), false, false),
    ] {
        let values = source
            .atoms
            .values()
            .map(|id| (*id, input.clone()))
            .collect();
        let word = source
            .observe(&mut f, t.clone(), &values, &BTreeMap::new())
            .unwrap();
        assert_eq!(word.atoms["ap0"], f.boolean(pos));
        assert_eq!(word.atoms["ap1"], f.boolean(gap));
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
        Ltl::Sequence(_) => panic!("PSL sequences are checked separately with Spot"),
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
fn cancellable_response_and_premises_have_checked_history_reductions() {
    let (design, source) = load(
        "P: assert property (@(posedge clk) disable iff(rst) p |-> s_eventually q); A: assume property (@(posedge clk) disable iff(p) q);",
    );
    assert_ne!(
        source.cancellations[0].condition,
        source.cancellations[1].condition
    );
    let c = &source.cancellations[0];
    let a = &source.cancellations[1];
    let ap = |signal: &str| {
        source
            .atoms
            .iter()
            .find_map(|(name, id)| match design.expression(*id).kind {
                ExprKind::Signal(id) if design.signal(id).name == signal => Some(name.clone()),
                _ => None,
            })
            .unwrap()
    };
    let premise_q = source
        .contract
        .assumptions
        .atoms()
        .into_iter()
        .find(|name| source.atoms.contains_key(name))
        .unwrap();
    let (p, q, d, c, a) = (
        ap("p"),
        ap("q"),
        &c.disabled,
        c.interrupted.as_ref().unwrap(),
        &a.disabled,
    );
    let proposal: Proposal = serde_json::from_value(serde_json::json!({
        "histories":[
            {"name":"pending", "initial":false,
             "update":format!("!{q} & (({p} & !{d}) | (pending & !{c}))")},
            {"name":"bad_assumption", "initial":false,
             "update":format!("bad_assumption | !({a} | {premise_q})")}
        ],
        "target":format!("G F (!pending | {c} | {q})"),
        "assumptions":"F G !bad_assumption"
    }))
    .unwrap();
    let solver = solver();
    let spot = spot();
    let checked = reduction::check(&source.contract, &proposal, &spot).unwrap();
    // Bind source observations to the actual checked monitor API. A single-
    // sample premise needs no inter-sample accumulator, and cancellation must
    // not clear a history that remembers an earlier premise violation.
    let mut f = Formula::default();
    let sample = f.bool_input("sample".into());
    let values = source
        .atoms
        .values()
        .map(|id| {
            let bit = f.bool_input(format!("expr_{}", id.0));
            (*id, f.logic_from_bool(bit))
        })
        .collect();
    let events = source
        .cancellations
        .iter()
        .map(|c| {
            (
                c.condition,
                CancellationEvent {
                    disabled: f.boolean(true),
                    occurred: f.boolean(true),
                },
            )
        })
        .collect();
    let observed = source
        .observe(&mut f, sample.clone(), &values, &events)
        .unwrap();
    let histories = proposal
        .histories
        .iter()
        .map(|h| {
            (
                h.name.clone(),
                (
                    f.bool_input(h.name.clone()),
                    f.bool_input(format!("next_{}", h.name)),
                ),
            )
        })
        .collect();
    let extension = checked
        .extend(&mut f, &observed.atoms, sample.clone(), &histories)
        .unwrap();
    let lost_violation = f.not(extension.next["bad_assumption"].clone());
    let mut assertions = vec![
        observed.relation,
        extension.relation,
        sample,
        extension.current["bad_assumption"].clone(),
    ];
    assert_eq!(
        solver
            .check(&Query::new(&assertions, &[]).unwrap())
            .unwrap()
            .status,
        Status::Sat
    );
    assertions.push(lost_violation);
    assert_eq!(
        solver
            .check(&Query::new(&assertions, &[]).unwrap())
            .unwrap()
            .status,
        Status::Unsat
    );
    let mut wrong = proposal;
    wrong.target = "True".into();
    assert!(reduction::check(&source.contract, &wrong, &spot).is_err());
}

#[test]
fn host_observations_accumulate_pulses_and_clear_only_after_sampling() {
    let (_, source) = source("p |-> s_eventually q");
    let c = &source.cancellations[0];
    let mut f = Formula::default();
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
        .map(|id| (*id, f.logic_known(1, 0, false)))
        .collect();
    let observation = source
        .observe(&mut f, sample.clone(), &values, &events)
        .unwrap();
    let (before, after) = observation.histories[c.interrupted.as_ref().unwrap()].clone();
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
            .observe(&mut f, sample, &values, &BTreeMap::new())
            .is_err()
    );
}

#[test]
fn cancellation_histories_share_only_the_same_step_event_in_one_sampling_domain() {
    let (_, source) = load(
        "P: assert property (@(posedge clk) disable iff (rst) s_eventually p);
        A: assume property (@(posedge clk) disable iff (q) s_eventually p);",
    );
    let [a, b] = source.cancellations.as_slice() else {
        panic!("expected two disables")
    };
    let names = [
        a.interrupted.as_ref().unwrap(),
        b.interrupted.as_ref().unwrap(),
    ];
    let mut f = Formula::default();
    let sample = f.bool_input("sample".into());
    let event = f.bool_input("event".into());
    let pulse = f.bool_input("pulse".into());
    let values = source
        .atoms
        .values()
        .map(|id| (*id, f.logic_known(1, 0, false)))
        .collect();
    let solver = solver();
    // Both conditions have the same instantaneous value. A different pulse
    // between samples must nevertheless distinguish their stored histories.
    for (second, expected) in [(event.clone(), Status::Unsat), (pulse, Status::Sat)] {
        let events = BTreeMap::from([
            (
                a.condition,
                CancellationEvent {
                    disabled: f.boolean(false),
                    occurred: event.clone(),
                },
            ),
            (
                b.condition,
                CancellationEvent {
                    disabled: f.boolean(false),
                    occurred: second,
                },
            ),
        ]);
        let obs = source
            .observe(&mut f, sample.clone(), &values, &events)
            .unwrap();
        let (_, post_a) = &obs.histories[names[0]];
        let (_, post_b) = &obs.histories[names[1]];
        let equal = f.eq(post_a.clone(), post_b.clone());
        let different = f.not(equal);
        let idle = f.not(sample.clone());
        let q = Query::new(
            &[
                obs.initial.clone(),
                obs.relation.clone(),
                idle.clone(),
                different,
            ],
            &[],
        )
        .unwrap();
        assert_eq!(solver.check(&q).unwrap().status, expected);

        // A second sampler can clear even while the first one retains.
        let other = f.bool_input("other_clock".into());
        let obs2 = source
            .observe(&mut f, other.clone(), &values, &events)
            .unwrap();
        let cleared = f.not(obs2.histories[names[0]].1.clone());
        let q = Query::new(
            &[
                obs.initial,
                obs.relation,
                obs2.initial,
                obs2.relation,
                idle,
                other,
                event.clone(),
                post_a.clone(),
                cleared,
            ],
            &[],
        )
        .unwrap();
        assert_eq!(solver.check(&q).unwrap().status, Status::Sat);
    }
}
