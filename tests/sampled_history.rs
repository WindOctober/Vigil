use vigil::ffi::CompileRequest;
use vigil::frontend::LoweredModel;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
use vigil::vir::*;

fn load(source: &str) -> LoweredModel {
    load_proof(
        source,
        r#"module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        endmodule"#,
    )
}

fn load_proof(source: &str, proof: &str) -> LoweredModel {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    let request = CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["dut".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    };
    vigil::frontend::lower_with_model(&request, proof, "proof.sva").unwrap()
}

fn system(loaded: &LoweredModel) -> TransitionSystem {
    TransitionSystem::with_options(
        &loaded.design.design,
        &loaded.graph.state_expressions(),
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap()
}

fn check(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let answer = Portfolio::new(config)
            .unwrap()
            .check(&Query::new(assertions, &[]).unwrap())
            .unwrap();
        assert_eq!(answer.status, expected, "{backend:?}");
    }
}

fn equal(s: &mut TransitionSystem, value: Logic, bits: &str) -> BoolTerm {
    let constant = match bits {
        "x" => s.formula.logic_x(value.width(), value.signed()),
        "z" => s.formula.logic_z(value.width(), value.signed()),
        _ => s.formula.logic_known(
            value.width(),
            u64::from_str_radix(bits, 2).unwrap(),
            value.signed(),
        ),
    };
    s.formula.same_value(value, constant)
}

fn input(s: &TransitionSystem, d: &Design, name: &str, after: bool) -> Logic {
    let i = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == name)
        .unwrap();
    if after {
        i.sampled.clone()
    } else {
        i.before.clone()
    }
}

const STABLE: &str = r#"module dut(input bit clk, rst_n, input logic [1:0] x);
    A: assume property (@(posedge clk) disable iff (!rst_n) $stable(x));
endmodule"#;

#[test]
fn past_reads_shared_four_state_taps_on_their_sampling_edge() {
    let loaded = load(
        r#"module dut(input bit clk, input logic [3:0] x);
        A: assume property (@(posedge clk) $past(x, 2) === x);
        B: assume property (@(posedge clk) $past(x, 8) === x);
        C: assume property (@(posedge clk) $past(x) === x);
        D: assume property (@(posedge clk) $stable(x));
    endmodule"#,
    );
    let d = &loaded.design.design;
    let mut requested = loaded.graph.state_expressions();
    let mut calls = Vec::new();
    for (i, e) in d.expressions.iter().enumerate() {
        if let ExprKind::SampledValue(SampledValueExpr::Past { ticks, .. }) = e.kind {
            let depth = ticks.map_or(1, |t| match &d.expression(t).kind {
                ExprKind::Constant(bits) => bits.value[0] as usize,
                _ => panic!("expected a fixed depth"),
            });
            let id = ExprId(i as u32);
            requested.push(id);
            calls.push((id, depth));
        }
    }
    let mut s = TransitionSystem::with_options(
        d,
        &requested,
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(s.histories.len(), 8);
    assert!(calls.iter().any(|(_, n)| *n == 8));
    let initial = s
        .initial_state(d, &InitialOptions::default())
        .unwrap()
        .predicate;
    let mut defaults = s.formula.boolean(true);
    for h in s.histories.clone() {
        let eq = equal(&mut s, h.before, "x");
        defaults = s.formula.and(defaults, eq);
    }
    check(std::slice::from_ref(&initial), Status::Sat);
    check(&[initial, s.formula.not(defaults)], Status::Unsat);
    for (clk_before, clk_after) in [("0", "1"), ("1", "0"), ("0", "0")] {
        let mut premises = vec![s.relation.clone()];
        for (after, bits) in [(false, clk_before), (true, clk_after)] {
            let clk = input(&s, d, "clk", after);
            premises.push(equal(&mut s, clk, bits));
        }
        let mut previous = input(&s, d, "x", false);
        let mut ok = s.formula.boolean(true);
        for h in &s.histories {
            let expected = if (clk_before, clk_after) == ("0", "1") {
                previous
            } else {
                h.before.clone()
            };
            let eq = s.formula.same_value(h.after.clone(), expected);
            ok = s.formula.and(ok, eq);
            previous = h.before.clone();
        }
        // The returned word is not a Boolean change flag. Compare both X/Z rails.
        for &(id, depth) in &calls {
            let tap = &s.histories[depth - 1];
            for (v, expected) in [
                (&s.pre_expressions[&id], &tap.before),
                (&s.expressions[&id], &tap.before),
                (&s.post_expressions[&id], &tap.after),
            ] {
                let eq = s.formula.same_value(v.clone(), expected.clone());
                ok = s.formula.and(ok, eq);
            }
        }
        check(&premises, Status::Sat);
        premises.push(s.formula.not(ok));
        check(&premises, Status::Unsat);
    }
}

#[test]
fn past_aliases_with_distinct_startup_defaults_do_not_share_a_tap() {
    let loaded = load(
        r#"module dut(input bit clk, input bit x);
        wire w = x;
        A: assume property (@(posedge clk) $past(x, 2) === 1'b0);
        B: assume property (@(posedge clk) $past(w, 2) === 1'bx);
    endmodule"#,
    );
    let mut s = system(&loaded);
    let initial = s
        .initial_state(&loaded.design.design, &InitialOptions::default())
        .unwrap()
        .predicate;
    check(std::slice::from_ref(&initial), Status::Sat);
    for assumption in &loaded.graph.contract().sampled {
        let expr = &s.pre_expressions[&assumption.condition.expression];
        let holds = s.formula.is_true(expr.clone());
        check(&[initial.clone(), s.formula.not(holds)], Status::Unsat);
    }
}

#[test]
fn unsupported_past_depth_is_not_approximated() {
    for (args, expected) in [("x,9", "depth 9"), ("x,9,en", "depth 9")] {
        let loaded = load(&format!(
            "module dut(input bit clk,en,x); A: assume property (@(posedge clk) $past({args})); endmodule"
        ));
        let err = TransitionSystem::with_expressions(
            &loaded.design.design,
            &loaded.graph.state_expressions(),
        )
        .unwrap_err();
        assert!(err.to_string().contains(expected), "{err}");
    }
}

#[test]
fn named_proof_history_counts_only_matching_edges_and_reads_old_value() {
    let loaded = load_proof(
        "module dut(input bit clk, input logic hit, other, input logic [3:0] data); endmodule",
        r#"module Proof;
           let prev = $past(data, 1, hit, @(posedge clk));
           (* vig_node, vig_initial *) property All; 1'b1; endproperty
           (* vig_edge, vig_from="All", vig_to="All" *) property Step; 1'b1; endproperty
           (* vig_rank, vig_region="All" *) property First; prev; endproperty
           (* vig_rank, vig_region="All" *) property Second; $past(data, 2, hit, @(posedge clk)); endproperty
           (* vig_rank, vig_region="All" *) property Other; $past(data, 1, other, @(posedge clk)); endproperty
           (* vig_rank, vig_region="All" *) property Pair; $past(prev, 1, other, @(posedge clk)); endproperty
           endmodule"#,
    );
    let d = &loaded.design.design;
    let ranks: Vec<_> = loaded.graph.ranks().iter().map(|r| r.expression).collect();
    let mut s = TransitionSystem::with_options(
        d,
        &ranks,
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let pre: Vec<_> = ranks
        .iter()
        .map(|id| s.pre_expressions[id].clone())
        .collect();
    let post: Vec<_> = ranks
        .iter()
        .map(|id| s.post_expressions[id].clone())
        .collect();
    let initial = s
        .initial_state(d, &InitialOptions::default())
        .unwrap()
        .predicate;
    let old: Vec<_> = pre.iter().map(|v| equal(&mut s, v.clone(), "x")).collect();
    let mut defaults = s.formula.boolean(true);
    for eq in old {
        defaults = s.formula.and(defaults, eq);
    }
    check(std::slice::from_ref(&initial), Status::Sat);
    check(&[initial, s.formula.not(defaults)], Status::Unsat);

    // Compare the full four-state words. The post-boundary inputs are free,
    // so using them instead of the source sample would falsify the implication.
    let data = input(&s, d, "data", false);
    // This RTL has no active event drivers. Merely observing a pin must not
    // forbid a simultaneous change on another pin, even during raw startup.
    let mut simultaneous = vec![s.relation.clone(), s.input_protocol.clone()];
    for (name, after, bits) in [
        ("clk", false, "0"),
        ("clk", true, "1"),
        ("other", false, "0"),
        ("other", true, "1"),
    ] {
        let v = input(&s, d, name, after);
        simultaneous.push(equal(&mut s, v, bits));
    }
    check(&simultaneous, Status::Sat);
    for (clk, next_clk, hit, other) in [
        ("0", "1", "1", "0"),
        ("0", "1", "0", "1"),
        ("0", "1", "1", "1"),
        ("0", "1", "x", "z"),
        ("1", "0", "1", "1"),
        ("0", "0", "1", "1"),
    ] {
        let mut premises = vec![s.relation.clone()];
        for (name, after, bits) in [
            ("clk", false, clk),
            ("clk", true, next_clk),
            ("hit", false, hit),
            ("other", false, other),
        ] {
            let v = input(&s, d, name, after);
            premises.push(equal(&mut s, v, bits));
        }
        let rising = (clk, next_clk) == ("0", "1");
        let mut ok = s.formula.boolean(true);
        for i in 0..4 {
            let event = rising && (if i >= 2 { other } else { hit }) == "1";
            let want = if !event {
                &pre[i]
            } else if i == 1 || i == 3 {
                &pre[0]
            } else {
                &data
            };
            let eq = s.formula.same_value(post[i].clone(), want.clone());
            ok = s.formula.and(ok, eq);
        }
        check(&premises, Status::Sat);
        premises.push(s.formula.not(ok));
        check(&premises, Status::Unsat);
    }
}

#[test]
fn nested_history_uses_recursive_defaults_and_the_previous_gate() {
    let loaded = load_proof(
        "module dut(input bit clk, hit, input logic data); logic flag = 1'b1; endmodule",
        r#"module Proof;
        let old_flag = $past(flag, 1, hit, @(posedge clk));
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        (* vig_rank, vig_region="Any" *) property Captured;
          $past(!old_flag, 1, hit, @(posedge clk)); endproperty
        (* vig_rank, vig_region="Any" *) property Gated;
          $past(data, 1, old_flag, @(posedge clk)); endproperty
        (* vig_rank, vig_region="Any" *) property Prior; old_flag; endproperty
        endmodule"#,
    );
    let d = &loaded.design.design;
    let ranks = loaded.graph.ranks();
    let mut s = TransitionSystem::with_options(
        d,
        &ranks.iter().map(|r| r.expression).collect::<Vec<_>>(),
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let frame = |name: &str| ranks.iter().find(|r| r.name == name).unwrap().expression;
    let captured = s.pre_expressions[&frame("Captured")].clone();
    let initial = s.initial_state(d, &Default::default()).unwrap().predicate;
    let zero = equal(&mut s, captured, "0");
    check(std::slice::from_ref(&initial), Status::Sat);
    check(&[initial, s.formula.not(zero)], Status::Unsat);

    let prior = s.pre_expressions[&frame("Prior")].clone();
    let held = s.pre_expressions[&frame("Gated")].clone();
    let actual = s.post_expressions[&frame("Gated")].clone();
    let data = input(&s, d, "data", false);
    let rising = [input(&s, d, "clk", false), input(&s, d, "clk", true)];
    for (old, expected) in [("1", data), ("0", held.clone()), ("x", held)] {
        let mut path = vec![s.relation.clone(), equal(&mut s, prior.clone(), old)];
        for (level, bit) in rising.iter().zip(["0", "1"]) {
            path.push(equal(&mut s, level.clone(), bit));
        }
        check(&path, Status::Sat);
        let eq = s.formula.same_value(actual.clone(), expected);
        path.push(s.formula.not(eq));
        check(&path, Status::Unsat);
    }
}

#[test]
fn rose_and_fell_compare_sampled_lsbs_including_unknown_previous_values() {
    for function in ["$rose", "$fell"] {
        let loaded = load(&format!(
            "module dut(input bit clk, input logic [1:0] x); A: assume property (@(posedge clk) {function}(x)); endmodule"
        ));
        let d = &loaded.design.design;
        let mut s = system(&loaded);
        let premise =
            vigil::environment::step_constraints(d, loaded.graph.contract(), &mut s).unwrap();
        let history = s.histories[0].before.clone();
        for previous in ["00", "01", "10", "11", "x", "z"] {
            for current in ["00", "01", "10", "11", "x", "z"] {
                let level = if function == "$rose" { '1' } else { '0' };
                let expected = if current.ends_with(level) && !previous.ends_with(level) {
                    Status::Sat
                } else {
                    Status::Unsat
                };
                let mut assertions = vec![premise.clone()];
                for (name, after, bits) in [
                    ("clk", false, "0"),
                    ("clk", true, "1"),
                    ("x", false, current),
                ] {
                    let value = input(&s, d, name, after);
                    assertions.push(equal(&mut s, value, bits));
                }
                assertions.push(equal(&mut s, history.clone(), previous));
                check(&assertions, expected);
            }
        }
    }
}

#[test]
fn sampled_disable_conditions_do_not_use_prospective_next_samples() {
    let loaded = load(
        r#"module dut(input bit clk, input logic x);
        A: assume property (@(posedge clk)
            disable iff ($stable(x, @(posedge clk))) 1'b1);
    endmodule"#,
    );
    let error = TransitionSystem::with_expressions(
        &loaded.design.design,
        &loaded.graph.state_expressions(),
    )
    .unwrap_err();
    assert!(error.to_string().contains("concurrent observation context"));
}

#[test]
fn disabled_samples_are_retained_and_intervening_half_cycles_are_not_history() {
    let loaded = load(STABLE);
    let d = &loaded.design.design;
    // The first rise samples 0 while disabled. Data changes to 1 during the
    // following half-cycle and returns to 0 before the next rise.
    for (last_sample, expected) in [("00", Status::Sat), ("01", Status::Unsat)] {
        let boundaries = [
            ("0", "0", "00"),
            ("1", "0", "01"),
            ("0", "1", last_sample),
            ("1", "1", "11"),
        ];
        let mut prior: Option<TransitionSystem> = None;
        let mut assertions = Vec::new();
        for index in 0..3 {
            let mut s = system(&loaded);
            assertions.push(s.relation.clone());
            if index == 0 {
                assertions.push(
                    s.initial_state(d, &InitialOptions::default())
                        .unwrap()
                        .predicate,
                );
            }
            assertions.push(
                vigil::environment::step_constraints(d, loaded.graph.contract(), &mut s).unwrap(),
            );
            for (after, (clk, reset, x)) in
                [(false, boundaries[index]), (true, boundaries[index + 1])]
            {
                for (name, bits) in [("clk", clk), ("rst_n", reset), ("x", x)] {
                    let v = input(&s, d, name, after);
                    assertions.push(equal(&mut s, v, bits));
                }
            }
            if let Some(previous) = &prior {
                for (old, new) in previous.histories.iter().zip(&s.histories) {
                    assertions.push(s.formula.same_value(old.after.clone(), new.before.clone()));
                }
                for (old, new) in previous.inputs.iter().zip(&s.inputs) {
                    assertions.push(
                        s.formula
                            .same_value(old.sampled.clone(), new.before.clone()),
                    );
                }
            }
            prior = Some(s);
        }
        check(&assertions, expected);
    }
}

#[test]
fn scheduled_preparation_does_not_replace_the_previous_clock_sample() {
    let loaded = load(STABLE);
    let d = &loaded.design.design;
    for (last_sample, expected) in [("00", Status::Sat), ("01", Status::Unsat)] {
        // Disabled first rise samples 0. Between rises x changes to 1 and may
        // return to 0. Preparation and the falling edge must not resample it.
        let boundaries = [
            ("0", "0", "00"),
            ("0", "0", "00"),
            ("1", "0", "00"),
            ("1", "1", "01"),
            ("0", "1", "01"),
            ("0", "1", last_sample),
            ("1", "1", last_sample),
        ];
        let mut prior: Option<TransitionSystem> = None;
        let mut assertions = Vec::new();
        for index in 0..6 {
            let mut s = system(&loaded);
            s.schedule_clocks(d, &["clk".into()]).unwrap();
            assertions.push(s.relation.clone());
            if index == 0 {
                assertions.push(
                    s.initial_state(d, &InitialOptions::default())
                        .unwrap()
                        .predicate,
                );
            }
            assertions.push(
                vigil::environment::step_constraints(d, loaded.graph.contract(), &mut s).unwrap(),
            );
            for (after, (clk, reset, x)) in
                [(false, boundaries[index]), (true, boundaries[index + 1])]
            {
                for (name, bits) in [("clk", clk), ("rst_n", reset), ("x", x)] {
                    let v = input(&s, d, name, after);
                    assertions.push(equal(&mut s, v, bits));
                }
            }
            if let Some(previous) = &prior {
                for (old, new) in previous.histories.iter().zip(&s.histories) {
                    assertions.push(s.formula.same_value(old.after.clone(), new.before.clone()));
                }
                for (old, new) in previous.inputs.iter().zip(&s.inputs) {
                    assertions.push(
                        s.formula
                            .same_value(old.sampled.clone(), new.before.clone()),
                    );
                }
                assertions.push(
                    s.formula.eq(
                        previous.clock_model.as_ref().unwrap().clocks[0]
                            .next
                            .clone(),
                        s.clock_model.as_ref().unwrap().clocks[0].current.clone(),
                    ),
                );
            }
            prior = Some(s);
        }
        check(&assertions, expected);
    }
}

#[test]
fn stable_and_changed_use_exact_four_state_samples_not_execution_inputs() {
    let loaded = load(
        r#"module dut(input bit clk, input logic [1:0] x);
        A: assume property (@(posedge clk) $stable(x));
        B: assume property (@(posedge clk) $changed(x));
    endmodule"#,
    );
    let d = &loaded.design.design;
    for (old, now, stable) in [
        ("x", "x", true),
        ("z", "z", true),
        ("x", "z", false),
        ("00", "01", false),
        ("11", "11", true),
    ] {
        let mut s = system(&loaded);
        let mut premises = vec![s.relation.clone()];
        for h in s.histories.clone() {
            premises.push(equal(&mut s, h.before, old));
        }
        let x = input(&s, d, "x", false);
        premises.push(equal(&mut s, x, now));
        // Current execution inputs deliberately differ from the sampled values.
        let x = input(&s, d, "x", true);
        premises.push(equal(&mut s, x, "10"));
        let a = loaded
            .graph
            .contract()
            .sampled
            .iter()
            .find(|a| a.condition.name == "A")
            .unwrap()
            .condition
            .expression;
        let b = loaded
            .graph
            .contract()
            .sampled
            .iter()
            .find(|a| a.condition.name == "B")
            .unwrap()
            .condition
            .expression;
        let values = [
            (s.pre_expressions[&a].clone(), stable),
            (s.expressions[&a].clone(), stable),
            (s.pre_expressions[&b].clone(), !stable),
        ];
        let mut conclusion = s.formula.boolean(true);
        for (value, truth) in values {
            let eq = equal(&mut s, value, if truth { "1" } else { "0" });
            conclusion = s.formula.and(conclusion, eq);
        }
        check(&premises, Status::Sat);
        premises.push(s.formula.not(conclusion));
        check(&premises, Status::Unsat);
    }
}

#[test]
fn first_sample_uses_declaration_and_type_defaults_not_source_initial_processes() {
    let loaded = load(
        r#"module dut(input bit clk);
        logic [1:0] declared = 2;
        logic [1:0] unset;
        wire [1:0] floating;
        wire [1:0] driven = 3;
        initial begin declared = 1; unset = 0; end
        A: assume property (@(posedge clk) $stable(declared));
        B: assume property (@(posedge clk) $stable(unset));
        C: assume property (@(posedge clk) $stable(floating));
        D: assume property (@(posedge clk) $stable(driven));
    endmodule"#,
    );
    let d = &loaded.design.design;
    let mut s = system(&loaded);
    let initial = s
        .initial_state(d, &InitialOptions::default())
        .unwrap()
        .predicate;
    check(std::slice::from_ref(&initial), Status::Sat);
    for h in s.histories.clone() {
        let ExprKind::Signal(id) = d.expression(*h.operands.first().unwrap()).kind else {
            panic!("expected signal")
        };
        let expected = if d.signal(id).name == "declared" {
            "10"
        } else {
            "x"
        };
        let eq = equal(&mut s, h.before, expected);
        let wrong = s.formula.not(eq);
        check(&[initial.clone(), wrong], Status::Unsat);
    }
    // None of these current samples equals its default sampled value.
    for assumption in &loaded.graph.contract().sampled {
        let value = s.pre_expressions[&assumption.condition.expression].clone();
        let true_now = s.formula.is_true(value);
        check(&[initial.clone(), true_now], Status::Unsat);
    }
}

#[test]
fn independent_edges_update_only_their_own_history_including_simultaneous_clocks() {
    let loaded = load(
        r#"module dut(input bit clk, other, input logic [1:0] x);
        A: assume property (@(posedge clk) $stable(x));
        B: assume property (@(negedge clk) $stable(x));
        C: assume property (@(posedge other) $stable(x));
    endmodule"#,
    );
    let d = &loaded.design.design;
    for other_rises in [false, true] {
        let mut s = system(&loaded);
        let mut premises = vec![s.relation.clone()];
        for (name, after, bits) in [
            ("clk", false, "0"),
            ("clk", true, "1"),
            ("other", false, "0"),
            ("other", true, if other_rises { "1" } else { "0" }),
            ("x", false, "11"),
            ("x", true, "00"),
        ] {
            let value = input(&s, d, name, after);
            premises.push(equal(&mut s, value, bits));
        }
        let mut conclusion = s.formula.boolean(true);
        for h in s.histories.clone() {
            premises.push(equal(&mut s, h.before, "01"));
            let fires = (d.signal(h.clock).name == "clk" && h.edge == EdgeKind::PosEdge)
                || (d.signal(h.clock).name == "other" && other_rises);
            let eq = equal(&mut s, h.after, if fires { "11" } else { "01" });
            conclusion = s.formula.and(conclusion, eq);
        }
        check(&premises, Status::Sat);
        premises.push(s.formula.not(conclusion));
        check(&premises, Status::Unsat);
    }
}

#[test]
fn startup_sequences_bind_history_across_steps_and_independent_initial_images() {
    let mut loaded = load(
        r#"module dut(input bit clk, rst_n, input logic [1:0] x);
        wire setup0 = !clk && !rst_n && x == 1;
        wire setup1 = clk && !rst_n && x == 2;
        wire setup2 = !clk && rst_n && x == 3;
        wire other0 = !clk && !rst_n && x == 2;
        A: assume property (@(posedge clk) disable iff (!rst_n) $stable(x));
    endmodule"#,
    );
    let d = &mut loaded.design.design;
    let mut requested = loaded.graph.state_expressions();
    let mut sequence = Vec::new();
    for name in ["setup0", "setup1", "setup2", "other0"] {
        let signal = d.signals().iter().find(|s| s.name == name).unwrap().clone();
        let expr = d.add_expr(Expr {
            kind: ExprKind::Signal(signal.id),
            ty: signal.ty,
            source: None,
        });
        requested.push(expr);
        sequence.push(expr);
    }
    let mut s = TransitionSystem::with_expressions(d, &requested).unwrap();
    let first = s
        .initial_state(
            d,
            &InitialOptions {
                sequence: sequence[..3].to_vec(),
                ..Default::default()
            },
        )
        .unwrap()
        .predicate;
    let second = s
        .initial_state(
            d,
            &InitialOptions {
                sequence: vec![sequence[3], sequence[1], sequence[2]],
                ..Default::default()
            },
        )
        .unwrap()
        .predicate;
    for (initial, expected) in [(&first, "01"), (&second, "10")] {
        check(std::slice::from_ref(initial), Status::Sat);
        let value = s.histories[0].before.clone();
        let eq = equal(&mut s, value, expected);
        let wrong = s.formula.not(eq);
        check(&[initial.clone(), wrong], Status::Unsat);
    }
    check(&[first, second], Status::Unsat);
}

#[test]
fn scheduled_history_ignores_input_changes_between_sampling_edges() {
    let loaded = load(
        r#"module dut(input bit clk, input bit [1:0] x);
        A: assume property (@(posedge clk) $stable(x));
    endmodule"#,
    );
    let d = &loaded.design.design;
    for (last, expected) in [("00", Status::Sat), ("01", Status::Unsat)] {
        // The intermediate value is legal, but must not replace the first sample.
        let boundaries = [
            ("0", "00"),
            ("0", "00"),
            ("1", "00"),
            ("1", "01"),
            ("0", "01"),
            ("0", last),
            ("1", last),
        ];
        let mut prior: Option<TransitionSystem> = None;
        let mut assertions = Vec::new();
        for index in 0..6 {
            let mut s = system(&loaded);
            s.schedule_clocks(d, &["clk".into()]).unwrap();
            assertions.push(s.relation.clone());
            if index == 0 {
                assertions.push(
                    s.initial_state(d, &InitialOptions::default())
                        .unwrap()
                        .predicate,
                );
            }
            assertions.push(
                vigil::environment::step_constraints(d, loaded.graph.contract(), &mut s).unwrap(),
            );
            for (after, (clk, x)) in [(false, boundaries[index]), (true, boundaries[index + 1])] {
                for (name, bits) in [("clk", clk), ("x", x)] {
                    let value = input(&s, d, name, after);
                    assertions.push(equal(&mut s, value, bits));
                }
            }
            if let Some(previous) = &prior {
                for (old, new) in previous.histories.iter().zip(&s.histories) {
                    assertions.push(s.formula.same_value(old.after.clone(), new.before.clone()));
                }
                for (old, new) in previous.inputs.iter().zip(&s.inputs) {
                    assertions.push(
                        s.formula
                            .same_value(old.sampled.clone(), new.before.clone()),
                    );
                }
                assertions.push(
                    previous
                        .clock_model
                        .as_ref()
                        .unwrap()
                        .link(&mut s.formula, s.clock_model.as_ref().unwrap()),
                );
            }
            prior = Some(s);
        }
        check(&assertions, expected);
    }
}

/// Check the predicates themselves, not a relation strengthened by assuming them.
fn check_sampled_tautologies(loaded: &LoweredModel, s: &mut TransitionSystem) {
    let mut all = s.formula.boolean(true);
    for a in &loaded.graph.contract().sampled {
        let yes = s
            .formula
            .is_true(s.pre_expressions[&a.condition.expression].clone());
        all = s.formula.and(all, yes);
    }
    assert!(!loaded.graph.contract().sampled.is_empty());
    check(&[s.relation.clone()], Status::Sat);
    check(&[s.relation.clone(), s.formula.not(all)], Status::Unsat);
}

#[test]
fn array_comparisons_and_history_observe_exactly_the_declared_keys() {
    for n in [5, 8] {
        for elem in ["bit", "logic"] {
            let lanes = |op: &str, a: &str, b: &str| {
                (0..n)
                    .map(|i| format!("({a}[{i}] {op} {b}[{i}])"))
                    .collect::<Vec<_>>()
                    .join(" && ")
            };
            let cases = lanes("===", "a", "b");
            let logical = lanes("==", "a", "b");
            let stable = lanes("===", "a", "$past(a)");
            let past_eq = lanes("==", "a", "$past(a)");
            let selected = (0..n)
                .map(|j| format!("i == 3'd{j} ? $past(a)[{j}] : "))
                .collect::<String>();
            let oob = if elem == "bit" { "8'h00" } else { "8'hxx" };
            let loaded = load(&format!(
                r#"module dut(input bit clk, input {elem} [7:0] a[0:{hi}], b[0:{hi}], input bit [2:0] i);
                A: assume property (@(posedge clk)
                    (($stable(a) === ({stable})) && ($changed(a) === !({stable}))) &&
                    (($past(a) == a) === ({past_eq})) && ($past(a)[i] === ({selected}{oob})) &&
                    ((a === b) === ({cases})) && ((a !== b) === !({cases})) &&
                    ((a == b) === ({logical})) && ((a != b) === !({logical})));
                endmodule"#,
                hi = n - 1
            ));
            let mut s = system(&loaded);
            check_sampled_tautologies(&loaded, &mut s);
        }
    }
}

#[test]
fn ambiguous_array_condition_merges_elements_per_lrm() {
    let loaded = load(
        r#"module dut(input bit clk, input logic [1:0] sel, input logic [7:0] a[3], b[3]);
        typedef logic [7:0] words[3];
        D: assume property (@(posedge clk) words'(a) === a);
        A: assume property (@(posedge clk)
            ((sel ? a : b) === (sel === 2'b00 ? b : a)) || $isunknown(sel));
        B: assume property (@(posedge clk)
            (sel !== 2'b0x) || ((sel ? a : b) === words'{sel ? a[0] : b[0], sel ? a[1] : b[1], sel ? a[2] : b[2]}));
        C: assume property (@(posedge clk) (sel !== 2'b1x) || ((sel ? a : b) === a));
        endmodule"#,
    );
    check_sampled_tautologies(&loaded, &mut system(&loaded));
}

#[test]
fn mixed_record_history_and_ambiguous_ternary_follow_lrm_default() {
    let loaded = load(
        r#"typedef struct { bit a; logic b; } rec;
        module dut(input bit clk, input rec s,t, input logic sel);
        A: assume property (@(posedge clk)
            ($stable(s) === ((s.a === $past(s).a) && (s.b === $past(s).b))) &&
            ((s == t) === ((s.a == t.a) && (s.b == t.b))) && ((s != t) === !(s == t)) &&
            ((s === t) === ((s.a === t.a) && (s.b === t.b))) && ((s !== t) === !(s === t)) &&
            (!$isunknown(sel) || ((sel ? s : t) === ((s === t) ? s : rec'{a:1'b0, b:1'bx}))));
        endmodule"#,
    );
    let mut s = system(&loaded);
    check_sampled_tautologies(&loaded, &mut s);
    let h = &s.histories[0];
    for cell in [&h.before, &h.after] {
        let illegal = s.formula.extract(cell.special(), 1, 1);
        let one = s.formula.bits(1, 1);
        let bad = s.formula.eq(illegal, one);
        check(&[s.relation.clone(), bad], Status::Unsat);
    }
}

#[test]
fn large_arrays_compare_extensionally_only_when_exact() {
    for (elem, n, op, allowed) in [
        ("bit", 2048, "==", true),
        ("logic", 2048, "===", true),
        ("logic", 2048, "!=", false),
        ("bit", 1025, "!==", false),
    ] {
        let loaded = load(&format!(
            "module dut(input bit clk, input {elem} a[{n}], b[{n}]); A: assume property (@(posedge clk) a {op} b); endmodule"
        ));
        let result = TransitionSystem::with_expressions(
            &loaded.design.design,
            &loaded.graph.state_expressions(),
        );
        if allowed {
            result.unwrap();
        } else {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("comparison exceeds element limit")
            );
        }
    }
}

#[test]
fn rose_and_fell_cannot_treat_aggregate_storage_as_bits() {
    for op in ["$rose", "$fell"] {
        let loaded = load(&format!(
            "module dut(input bit clk, input logic a[3]); A: assume property (@(posedge clk) {op}(a)); endmodule"
        ));
        let error = TransitionSystem::with_expressions(
            &loaded.design.design,
            &loaded.graph.state_expressions(),
        )
        .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("$rose/$fell requires a packed integral operand"),
            "{error}"
        );
    }
}

#[test]
fn model_state_patterns_and_signing_use_the_rtl_expression_path() {
    let loaded = load_proof(
        r#"module dut(input logic [3:0] x,y);
        typedef struct packed { logic [3:0] a,b; } pair;
        typedef logic [3:0] words[2];
        endmodule"#,
        r#"module Proof;
        function automatic logic [7:0] streamed(input logic [7:0] v); return {>>{v}}; endfunction
        (* vig_node, vig_initial *) property All; pair'{a:$unsigned(x),b:y} === {x,y}; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Step; 1'b1; endproperty
        (* vig_rank,vig_region="All" *) property R; $unsigned($signed(x)); endproperty
        (* vig_lemma *) property Good; (words'{2{x}} === words'{x,x}) &&
            (streamed({x,y}) === {x,y}) && (({x,y} == "A") === ({x,y} == 8'h41)); endproperty
        endmodule"#,
    );
    let rank = loaded.graph.ranks()[0].expression;
    let mut exprs = loaded.graph.state_expressions();
    exprs.push(rank);
    let mut s = TransitionSystem::with_expressions(&loaded.design.design, &exprs).unwrap();
    for id in exprs {
        let value = s.pre_expressions[&id].clone();
        let valid = if id == rank {
            let x = input(&s, &loaded.design.design, "x", false);
            s.formula.same_value(value, x)
        } else {
            s.formula.is_true(value)
        };
        check(&[s.formula.not(valid)], Status::Unsat);
    }
}

#[test]
fn padded_history_keys_are_unobservable_but_the_clock_still_samples_each_leaf() {
    let loaded = load(
        "module dut(input bit clk, input logic [7:0] a[0:4]); A: assume property (@(posedge clk) $stable(a)); endmodule",
    );
    let d = &loaded.design.design;
    let mut s = system(&loaded);
    let h = s.histories[0].clone();
    let a = input(&s, d, "a", false);
    let id = loaded.graph.contract().sampled[0].condition.expression;
    let stable = s.formula.is_true(s.pre_expressions[&id].clone());
    // Deliberately make the raw SMT arrays differ at key 7, even when stable.
    let k = s.formula.bits(3, 7);
    let old_pad = s.formula.select(h.before.payload(), k.clone());
    let new_pad = s.formula.select(a.payload(), k);
    let same = s.formula.eq(old_pad, new_pad);
    check(
        &[s.relation.clone(), stable, s.formula.not(same)],
        Status::Sat,
    );

    let initial = s
        .initial_state(d, &InitialOptions::default())
        .unwrap()
        .predicate;
    for i in 0..5 {
        let cell = h.before.array_leaf(&mut s.formula, &h.ty, i).unwrap();
        let default = equal(&mut s, cell, "x");
        check(&[initial.clone(), s.formula.not(default)], Status::Unsat);
    }
    for (clk, next_clk, sampled) in [("0", "1", &a), ("1", "0", &h.before)] {
        let mut premises = vec![s.relation.clone()];
        for (after, bits) in [(false, clk), (true, next_clk)] {
            let clock = input(&s, d, "clk", after);
            premises.push(equal(&mut s, clock, bits));
        }
        let mut correct = s.formula.boolean(true);
        for i in 0..5 {
            let actual = h.after.array_leaf(&mut s.formula, &h.ty, i).unwrap();
            let expected = sampled.array_leaf(&mut s.formula, &h.ty, i).unwrap();
            let eq = s.formula.same_value(actual, expected);
            correct = s.formula.and(correct, eq);
        }
        check(&premises, Status::Sat);
        premises.push(s.formula.not(correct));
        check(&premises, Status::Unsat);
    }
}
