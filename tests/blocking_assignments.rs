use vigil::ffi::CompileRequest;
use vigil::frontend::lower;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::TransitionSystem;
use vigil::vir::Design;

fn load(source: &str) -> Design {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    lower(&CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["test".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    })
    .unwrap()
    .design
}

fn storage(s: &TransitionSystem, d: &Design, name: &str) -> (Logic, Logic) {
    let u = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == name)
        .unwrap();
    (u.before.clone(), u.after.clone())
}

fn input(s: &TransitionSystem, d: &Design, name: &str) -> (Logic, Logic) {
    let i = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == name)
        .unwrap();
    (i.before.clone(), i.sampled.clone())
}

fn known(f: &mut Formula, value: &Logic) -> BoolTerm {
    let zero = f.bits(value.width(), 0);
    f.eq(value.special(), zero)
}

fn equal(f: &mut Formula, value: Logic, n: u64) -> BoolTerm {
    let expected = f.logic_known(value.width(), n, value.signed());
    f.same_value(value, expected)
}

fn conjunction(f: &mut Formula, conditions: Vec<BoolTerm>) -> BoolTerm {
    conditions
        .into_iter()
        .fold(f.boolean(true), |a, b| f.and(a, b))
}

fn prove(f: &mut Formula, premises: Vec<BoolTerm>, conclusion: BoolTerm) {
    let mut counterexample = premises.clone();
    counterexample.push(f.not(conclusion));
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (assertions, expected) in [(&premises, Status::Sat), (&counterexample, Status::Unsat)] {
            let answer = solver.check(&Query::new(assertions, &[]).unwrap()).unwrap();
            assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
        }
    }
}

fn rising(s: &mut TransitionSystem, d: &Design) -> Vec<BoolTerm> {
    let (old, new) = input(s, d, "clk");
    vec![
        s.relation.clone(),
        equal(&mut s.formula, old, 0),
        equal(&mut s.formula, new, 1),
    ]
}

#[test]
fn immediate_substitution_nba_capture_and_commit_priority_are_distinct() {
    let d = load(
        r#"module test(input logic clk, input logic [3:0] data);
        logic [3:0] a, b, c, observed;
        always @(posedge clk) begin
            a = data;
            b <= a;
            a += 4'd1;
            c = a;
            a <= a + 4'd2;
            a = 0;
            observed <= a;
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let (_, data) = input(&s, &d, "data");
    let mut premises = rising(&mut s, &d);
    premises.push(known(&mut s.formula, &data));
    let results: Vec<_> = ["a", "b", "c", "observed"]
        .map(|n| storage(&s, &d, n).1)
        .into();
    let f = &mut s.formula;
    let one = f.bits(4, 1);
    let three = f.bits(4, 3);
    let expected_a = f.bv("bvadd", data.payload(), three);
    let expected_c = f.bv("bvadd", data.payload(), one);
    let mut checks: Vec<_> = results.iter().map(|v| known(f, v)).collect();
    checks.extend([
        f.eq(results[0].payload(), expected_a),
        f.eq(results[1].payload(), data.payload()),
        f.eq(results[2].payload(), expected_c),
        equal(f, results[3].clone(), 0),
    ]);
    let conclusion = conjunction(f, checks);
    prove(f, premises, conclusion);
}

#[test]
fn conditional_nba_presence_survives_later_blocking_writes_and_four_state_branches() {
    let d = load(
        r#"module test(input logic clk, select_a, select_b);
        logic [3:0] q, observed, held, after_case;
        always @(posedge clk) begin
            if (select_a) q <= 4'd3;
            q = 4'd5;
            if (select_b) q <= 4'd7;
            q = 4'd9;
            observed <= q;
            if (select_a) held = q;
            case (select_b)
                1'b0: after_case = held;
                1'b1: after_case = 4'd1;
                default: after_case = 4'd2;
            endcase
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let (_, ca) = input(&s, &d, "select_a");
    let (_, cb) = input(&s, &d, "select_b");
    let (held, held_after) = storage(&s, &d, "held");
    let q = storage(&s, &d, "q").1;
    let observed = storage(&s, &d, "observed").1;
    let after_case = storage(&s, &d, "after_case").1;
    for a in 0..4 {
        for b in 0..4 {
            let mut premises = rising(&mut s, &d);
            let f = &mut s.formula;
            for (v, encoding) in [(&ca, a), (&cb, b)] {
                let payload = f.bits(1, encoding & 1);
                let special = f.bits(1, encoding >> 1);
                premises.push(f.eq(v.payload(), payload));
                premises.push(f.eq(v.special(), special));
            }
            premises.push(equal(f, held.clone(), 6));
            let held_value = if a == 1 { 9 } else { 6 };
            let checks = vec![
                equal(
                    f,
                    q.clone(),
                    if b == 1 {
                        7
                    } else if a == 1 {
                        3
                    } else {
                        9
                    },
                ),
                equal(f, observed.clone(), 9),
                equal(f, held_after.clone(), held_value),
                equal(
                    f,
                    after_case.clone(),
                    if b == 0 {
                        held_value
                    } else if b == 1 {
                        1
                    } else {
                        2
                    },
                ),
            ];
            let conclusion = conjunction(f, checks);
            prove(f, premises, conclusion);
        }
    }
    // With no edge, neither immediate writes nor queued NBAs take effect.
    let (old, new) = input(&s, &d, "clk");
    let same_clock = s.formula.same_value(old, new);
    let checks = s
        .updates
        .iter()
        .map(|u| s.formula.same_value(u.before.clone(), u.after.clone()))
        .collect();
    let conclusion = conjunction(&mut s.formula, checks);
    prove(
        &mut s.formula,
        vec![s.relation.clone(), same_clock],
        conclusion,
    );
}

#[test]
fn blocking_races_and_combinational_rescheduling_are_rejected_before_publication() {
    for body in [
        "always @(posedge clk) q = data; always @(posedge clk) r <= q;",
        "always @(posedge clk) r <= q; always @(posedge clk) q = data;",
        "always @(posedge clk) r <= q ^ q; always @(posedge clk) q = data;",
        "wire n = q; always @(posedge clk) begin q = data; r <= n; end",
        "wire n = q; always @(posedge clk) r <= n; always @(posedge clk) q = data;",
        "logic n; always_comb n = q; always @(posedge clk) begin q = data; r <= n; end",
    ] {
        let d = load(&format!(
            "module test(input logic clk, data); logic q, r; {body} endmodule"
        ));
        let error = TransitionSystem::from_design(&d).unwrap_err();
        assert!(
            error.to_string().contains("requiring event scheduling"),
            "{body}: {error}"
        );
    }
}

#[test]
fn independent_clocked_processes_can_mix_assignment_styles_without_sharing_mutable_reads() {
    let d = load(
        r#"module test(input logic clk, data);
        logic q, r;
        always @(posedge clk) q = data;
        always @(posedge clk) r <= data;
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let premises = rising(&mut s, &d);
    let (_, data) = input(&s, &d, "data");
    let q = storage(&s, &d, "q").1;
    let r = storage(&s, &d, "r").1;
    let q_ok = s.formula.same_value(q, data.clone());
    let r_ok = s.formula.same_value(r, data);
    let conclusion = s.formula.and(q_ok, r_ok);
    prove(&mut s.formula, premises, conclusion);
}

#[test]
fn original_pwm_sources_build_transitions_with_old_counter_reads() {
    for id in 1..=12 {
        let path = format!(
            "{}/benchmark/Liveness/cases/LIV-{id:06}/case.json",
            env!("CARGO_MANIFEST_DIR")
        );
        let case = vigil::case::Case::read(std::path::Path::new(&path)).unwrap();
        let d = lower(&case.request).unwrap().design;
        let mut s = TransitionSystem::from_design(&d).unwrap();
        s.schedule_clocks(&d, &case.clocks).unwrap();
        let (q0, q1) = storage(&s, &d, "cnt_R");
        let red = storage(&s, &d, "pulse_red").1;
        let (_, sw) = input(&s, &d, "sw");
        let mut premises = rising(&mut s, &d);
        premises.push(known(&mut s.formula, &q0));
        premises.push(equal(&mut s.formula, sw, 0));
        let f = &mut s.formula;
        let one = f.bits(q0.width(), 1);
        let expected_count = f.bv("bvadd", q0.payload(), one);
        // With sw=0 the threshold is 2^(width-5): compare independently
        // through the upper five bits, rather than reusing the SV comparator.
        let upper = f.extract(q0.payload(), q0.width() - 1, q0.width() - 5);
        let zero = f.bits(5, 0);
        let below = f.eq(upper, zero);
        let bit1 = f.bits(1, 1);
        let bit0 = f.bits(1, 0);
        let expected_red = f.ite(below, bit1, bit0);
        let checks = vec![
            known(f, &q1),
            known(f, &red),
            f.eq(q1.payload(), expected_count),
            f.eq(red.payload(), expected_red),
        ];
        let conclusion = conjunction(f, checks);
        prove(f, premises, conclusion);
        // This is frontend/transition admission, not a liveness proof.
        vigil::verification::task::Task::new(
            case.request,
            "liveness_a".into(),
            vigil::initialization::InitialState::Auto,
            case.clocks,
            vigil::symbolic::transition::TransitionOptions {
                input_domain: case.input_domain,
                undriven_nets: case.undriven_nets,
            },
        )
        .unwrap();
    }
}
