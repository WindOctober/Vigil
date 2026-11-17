use vigil::ffi::CompileRequest;
use vigil::frontend::LoweredModel;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
use vigil::vir::*;

fn load(source: &str) -> LoweredModel {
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
    vigil::frontend::lower_with_model(
        &request,
        r#"module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        endmodule"#,
        "proof.sva",
    )
    .unwrap()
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
        let ExprKind::Signal(id) = d.expression(h.expression).kind else {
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
