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
fn procedural_attempts_follow_reaching_guards_not_expression_paths_or_nbas() {
    use vigil::logic::source::SourceContract;
    let d = load(
        r#"module test(input bit clk, sel, a, b, en);
        bit tmp, queued;
        always @(posedge clk) begin
            tmp = sel ? a : b;
            queued <= en;
            if (en) Independent: assume property (s_eventually a);
            if (tmp) Dependent: assert property (s_eventually tmp);
            if (queued) Old: cover property (a);
        end endmodule"#,
    );
    let prop = |name| d.properties().iter().find(|p| p.name == name).unwrap().id;
    let contract = SourceContract::read(&d, prop("Dependent")).unwrap();
    assert_eq!(contract.starts.len(), 2); // No cover in the verification contract.
    let mut s = TransitionSystem::with_expressions(
        &d,
        &contract.atoms.values().copied().collect::<Vec<_>>(),
    )
    .unwrap();
    let val = |name| input(&s, &d, name).1;
    let (en, sel, a, b) = (val("en"), val("sel"), val("a"), val("b"));
    let old = storage(&s, &d, "queued").0;
    let chosen = s.formula.conditional(sel, a, b);
    let event = s.events[0].guard.clone();
    let f = &mut s.formula;
    let mut checks = Vec::new();
    for (name, expected) in [("Independent", en), ("Dependent", chosen), ("Old", old)] {
        let enabled = f.is_true(expected);
        let expected = f.and(event.clone(), enabled);
        checks.push(f.eq(expected, s.assertion_starts[&prop(name)].clone()));
    }
    // The guard sees the blocking write. The property operand still samples old tmp.
    let sample_id = contract
        .atoms
        .values()
        .find(|&&id| {
            matches!(d.expression(id).kind,
        vigil::vir::ExprKind::Signal(signal) if d.signal(signal).name == "tmp")
        })
        .unwrap();
    let tmp = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "tmp")
        .unwrap();
    checks.push(f.same_value(s.pre_expressions[sample_id].clone(), tmp.before.clone()));
    let all = conjunction(f, checks);
    prove(f, vec![s.relation.clone()], all);
}

#[test]
fn specialized_for_counts_symbolic_inputs_and_captures_nba_indices() {
    let d = load(
        r#"module count #(parameter int N = 0)(input bit clk, input bit [3:0] data,
                output bit [3:0] q, output bit [3:0] mask);
            bit [3:0] sum, mirror;
            always_comb for (int k=0; k<4; k++) mirror[k] = data[k];
            always_comb begin
                sum = 0;
                for (int i=0; i<N; i++) begin
                    automatic int j = i;
                    sum += mirror[j];
                end
            end
            always @(posedge clk) begin
                q <= sum;
                mask <= 0;
                for (int i=N-1; i>=0; --i) mask[i] <= data[i];
            end
        endmodule
        module test(input bit clk, input bit [3:0] data);
            count #(0) zero(clk,data,,);
            count #(2) two(clk,data,,);
            count #(4) four(clk,data,,);
        endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let (_, data) = input(&s, &d, "data");
    let premises = rising(&mut s, &d);
    let mut checks = Vec::new();
    for u in &s.updates {
        let signal = d.signal(u.signal);
        let n = match d.scope(signal.scope).name.as_str() {
            "zero" => 0,
            "two" => 2,
            "four" => 4,
            _ => panic!("unexpected instance"),
        };
        let f = &mut s.formula;
        let mut expected = f.bits(4, 0);
        match signal.name.as_str() {
            "q" => {
                for i in 0..n {
                    let bit = f.extract(data.payload(), i, i);
                    let zeros = f.bits(3, 0);
                    let word = f.concat(zeros, bit);
                    expected = f.bv("bvadd", expected, word);
                }
            }
            "mask" => {
                let mask = f.bits(4, (1u64 << n) - 1);
                expected = f.bv("bvand", data.payload(), mask);
            }
            other => panic!("unexpected storage {other}"),
        }
        checks.push(known(f, &u.after));
        checks.push(f.eq(u.after.payload(), expected));
    }
    assert_eq!(checks.len(), 12);
    let conclusion = conjunction(&mut s.formula, checks);
    prove(&mut s.formula, premises, conclusion);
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
fn one_active_write_admits_exactly_the_ordered_captures() {
    for (net, reverse) in [("q", false), ("q", true), ("decoded", false)] {
        let writer = "always @(posedge clk) q = data;";
        let reader = format!("always @(posedge clk) begin a <= {net}; b <= {net}; end");
        let procs = if reverse {
            format!("{reader} {writer}")
        } else {
            format!("{writer} {reader}")
        };
        let d = load(&format!(
            "module test(input logic clk, data); logic q,a,b; wire decoded = ~q; {procs} endmodule"
        ));
        let mut s = TransitionSystem::from_design(&d).unwrap();
        let mut base = rising(&mut s, &d);
        let (q, after) = storage(&s, &d, "q");
        let data = input(&s, &d, "data").1;
        base.push(equal(&mut s.formula, q, 0));
        base.push(equal(&mut s.formula, data, 1));
        let a = storage(&s, &d, "a").1;
        let b = storage(&s, &d, "b").1;
        let old = u64::from(net == "decoded");
        for (first, second) in [
            (old, old),
            (old, 1 - old),
            (1 - old, 1 - old),
            (1 - old, old),
        ] {
            let mut trace = base.clone();
            trace.push(equal(&mut s.formula, a.clone(), first));
            trace.push(equal(&mut s.formula, b.clone(), second));
            for backend in Backend::ALL {
                let mut cfg = Config::new(env!("CARGO_BIN_EXE_vigil"));
                cfg.backends = vec![backend];
                let answer = Portfolio::new(cfg)
                    .unwrap()
                    .check(&Query::new(&trace, &[]).unwrap())
                    .unwrap();
                assert_eq!(
                    answer.status,
                    if first != old && second == old {
                        Status::Unsat
                    } else {
                        Status::Sat
                    }
                );
            }
        }
        let updated = equal(&mut s.formula, after, 1);
        prove(&mut s.formula, base, updated);
    }
}

#[test]
fn schedule_selects_an_actual_four_state_word_and_requires_the_writer_to_fire() {
    use vigil::symbolic::transition::{InputDomain, TransitionOptions};
    let d = load(
        "module test(input bit clk, tick, input logic [3:0] data); logic [3:0] q,r;
        always @(posedge tick) q = data; always @(posedge clk) r <= q; endmodule",
    );
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        TransitionOptions {
            input_domain: InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let mut reads = rising(&mut s, &d);
    let (q, _) = storage(&s, &d, "q");
    let (_, r) = storage(&s, &d, "r");
    let (_, data) = input(&s, &d, "data");
    let (before, after) = input(&s, &d, "tick");
    let sees_old = s.formula.same_value(r.clone(), q);
    let sees_new = s.formula.same_value(r, data);
    let whole_word = s.formula.or(sees_old.clone(), sees_new);
    prove(&mut s.formula, reads.clone(), whole_word);
    reads.push(s.formula.same_value(before, after));
    prove(&mut s.formula, reads, sees_old);
}

#[test]
fn multiple_blocking_writes_preserve_every_intermediate_value_in_source_order() {
    let d = load(
        "module test(input bit clk); bit [1:0] q,a,b;
        always @(posedge clk) begin q = 1; q = q + 1; end
        always @(posedge clk) begin a <= q; b <= q; end endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let mut rising = rising(&mut s, &d);
    let (q, _) = storage(&s, &d, "q");
    rising.push(equal(&mut s.formula, q, 0));
    let a = storage(&s, &d, "a").1;
    let b = storage(&s, &d, "b").1;
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for x in 0..4 {
            for y in 0..4 {
                let mut run = rising.clone();
                run.push(equal(&mut s.formula, a.clone(), x));
                run.push(equal(&mut s.formula, b.clone(), y));
                let expected = if x <= y && y <= 2 {
                    Status::Sat
                } else {
                    Status::Unsat
                };
                assert_eq!(
                    solver
                        .check(&Query::new(&run, &[]).unwrap())
                        .unwrap()
                        .status,
                    expected,
                    "{backend:?}: {x},{y}"
                );
            }
        }
    }
}

const CYCLE: &str = "module test(input bit clk); bit q, r;
    always @(posedge clk) q = r; always @(posedge clk) r = q; endmodule";

#[test]
fn cyclic_reads_follow_one_total_order() {
    let d = load(CYCLE);
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let (q, q_next) = storage(&s, &d, "q");
    let (r, r_next) = storage(&s, &d, "r");
    let mut step = rising(&mut s, &d);
    step.push(equal(&mut s.formula, q, 0));
    step.push(equal(&mut s.formula, r, 1));
    let order = s.schedule_before("test#0", "test#1").unwrap();
    for (first, value) in [(order.clone(), 1), (s.formula.not(order), 0)] {
        let mut run = step.clone();
        run.push(first);
        let q_ok = equal(&mut s.formula, q_next.clone(), value);
        let r_ok = equal(&mut s.formula, r_next.clone(), value);
        let both = s.formula.and(q_ok, r_ok);
        prove(&mut s.formula, run, both);
    }
}

#[test]
fn expression_reader_uses_one_ordered_four_state_word() {
    let d = load(
        "module test(input bit clk, data); logic q,r;
        always @(posedge clk) r <= q ^ q; always @(posedge clk) q = data; endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let mut run = rising(&mut s, &d);
    let q = storage(&s, &d, "q").0;
    let r = storage(&s, &d, "r").1;
    let x = s.formula.logic_x(1, false);
    run.push(s.formula.same_value(q, x.clone()));
    let first = s.schedule_before("test#1", "test#0").unwrap();
    let zero = s.formula.logic_known(1, 0, false);
    let expected = s.formula.logic_ite(first, zero, x);
    let capture = s.formula.same_value(r, expected);
    prove(&mut s.formula, run, capture);
}

#[test]
fn nonlinear_ring_admits_all_six_orders_but_no_causal_cycle() {
    let d = load(
        "module test(input bit clk, en); bit [1:0] a,b,c;
        always @(posedge clk) if (en) a=b;
        always @(posedge clk) case (en) 1: b=c; default: b=0; endcase
        always @(posedge clk) c=a; endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let mut step = rising(&mut s, &d);
    let en = input(&s, &d, "en").1;
    step.push(equal(&mut s.formula, en, 1));
    let words = ["a", "b", "c"].map(|name| storage(&s, &d, name));
    for (i, (word, _)) in words.iter().enumerate() {
        step.push(equal(&mut s.formula, word.clone(), i as u64));
    }
    let labels = ["test#0", "test#1", "test#2"];
    for i in 0..3 {
        for j in (0..3).filter(|&j| i != j) {
            let k = 3 - i - j;
            let mut run = step.clone();
            run.push(s.schedule_before(labels[i], labels[j]).unwrap());
            run.push(s.schedule_before(labels[j], labels[k]).unwrap());
            let mut result = [0, 1, 2];
            for p in [i, j, k] {
                result[p] = result[(p + 1) % 3];
            }
            let mut correct = s.schedule_before(labels[i], labels[k]).unwrap();
            for (n, (_, post)) in words.iter().enumerate() {
                let eq = equal(&mut s.formula, post.clone(), result[n]);
                correct = s.formula.and(correct, eq);
            }
            prove(&mut s.formula, run, correct);
        }
    }
}

#[test]
fn schedule_before_splits_successor_coverage_not_boundary_state() {
    use vigil::verification::{Frame, Obligation, Verdict, verify_coverage};
    let dir = tempfile::tempdir().unwrap();
    let rtl = dir.path().join("test.sv");
    std::fs::write(&rtl, CYCLE).unwrap();
    let request = CompileRequest {
        source_files: vec![rtl.display().to_string()],
        top_modules: vec!["test".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    };
    let model = |node, extra| {
        let source = format!(
            r#"module Cover;
          (* vig_observe="schedule_before", vig_of="test#0:test#1" *) logic q_first;
          (* vig_initial, vig_node *) property N; {node}; endproperty
          (* vig_edge, vig_from="N", vig_to="N" *) property Q; q_first; endproperty
          {extra} endmodule"#
        );
        vigil::frontend::lower_with_model(&request, &source, "proof.sva")
    };
    assert!(
        model("q_first", "")
            .err()
            .unwrap()
            .to_string()
            .contains("vig_edge")
    );
    for entry in [
        r#"(* vig_lemma *) property L; q_first; endproperty"#,
        r#"(* vig_invariant, vig_on="N" *) property I; q_first; endproperty"#,
        r#"(* vig_rank, vig_region="N" *) property Rank; q_first; endproperty"#,
        r#"(* vig_activation, vig_on="Rank" *) property A; q_first; endproperty"#,
        r#"(* vig_precheck_support, vig_on="N" *) property S; q_first; endproperty"#,
        r#"(* vig_edge, vig_from="N", vig_to="N" *) property Past; $past(q_first,1,,@(posedge clk)); endproperty"#,
    ] {
        let error = model("1'b1", entry).err().unwrap().to_string();
        assert!(
            error.contains("schedule_before") && error.contains("vig_edge"),
            "{error}"
        );
    }
    let reverse = r#"(* vig_edge, vig_from="N", vig_to="N" *) property R; !q_first; endproperty"#;
    for (node, extra, expected) in [
        ("1'b1", reverse, Verdict::Proven),
        ("1'b1", "", Verdict::CoverageFailed),
        ("1'b0", reverse, Verdict::CoverageFailed),
    ] {
        let m = model(node, extra).unwrap();
        let design = &m.design.design;
        let mut s =
            TransitionSystem::with_expressions(design, &m.graph.state_expressions()).unwrap();
        let initial = s.declaration_initial.clone();
        let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
        let report = verify_coverage(design, &m.graph, &mut s, initial, &solver).unwrap();
        assert_eq!(report.verdict, expected);
        if extra.is_empty() {
            let failure = report
                .checks
                .iter()
                .find(|c| {
                    matches!(c.obligation, Obligation::SuccessorCoverage(_))
                        && c.answer.status == Status::Sat
                })
                .unwrap();
            let [obs] = &failure.proof_witness[..] else {
                panic!("missing or duplicated schedule observation")
            };
            assert_eq!(
                (&*obs.name, obs.frame, &*obs.bits),
                ("q_first", Frame::Before, "0")
            );
        } else if node == "1'b0" {
            let failure = report
                .checks
                .iter()
                .find(|c| {
                    c.obligation == Obligation::InitialCoverage && c.answer.status == Status::Sat
                })
                .unwrap();
            assert!(failure.proof_witness.is_empty());
        }
    }
}

#[test]
fn intermediate_propagation_and_combinational_feedback_fail_closed() {
    for body in [
        "wire n = q; always @(posedge clk) begin q = 0; q = data; end always @(posedge clk) r <= n;",
        "wire n = q; always @(posedge clk) begin r <= n; q = data; r <= n; end",
        "always @(posedge clk) begin q = data; q <= 0; end always @(posedge clk) r = q;",
        "logic n; always_latch if (data) n = q; always @(posedge clk) q = r; always @(posedge clk) r = n;",
        "logic n; always @* n = q; always @(posedge clk) q = r; always @(posedge clk) r = q;",
        "always @(posedge clk) begin if (r) q = 0; q = data; end always @(posedge clk) r = q;",
        "wire n = q; always @(posedge clk) begin q = data; r <= n; end",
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
            "{}/benchmark/Liveness/cases/LIV-{id:06}/vigil.toml",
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
        // The symbolic update checks above are independent of any property rule.
    }
}
