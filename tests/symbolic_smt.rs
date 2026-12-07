use std::path::PathBuf;

use vigil::ffi::CompileRequest;
use vigil::frontend::lower;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::TransitionSystem;
use vigil::vir::*;

fn prove(f: &Formula, premises: &[BoolTerm], conclusion: BoolTerm) {
    let mut f = f.clone();
    let negated = f.not(conclusion);
    let mut counterexample = premises.to_vec();
    counterexample.push(negated);
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let portfolio = Portfolio::new(config).unwrap();
        // Non-vacuity is checked independently on every backend.
        for (assertions, expected) in [
            (premises, Status::Sat),
            (counterexample.as_slice(), Status::Unsat),
        ] {
            let answer = portfolio
                .check(&Query::new(assertions, &[]).unwrap())
                .unwrap();
            assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
        }
    }
}

fn known_eq(f: &mut Formula, a: Logic, value: u64) -> BoolTerm {
    let b = f.logic_known(a.width(), value, a.signed());
    f.same_value(a, b)
}

fn request(top: &str) -> CompileRequest {
    CompileRequest {
        source_files: vec![format!(
            "{}/tests/fixtures/{top}.sv",
            env!("CARGO_MANIFEST_DIR")
        )],
        top_modules: vec![top.into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    }
}

fn lfsr(width: u32) -> CompileRequest {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    CompileRequest {
        source_files: vec![
            root.join("benchmark/Liveness/opentitan-fpv/local/prim_lfsr.sv")
                .display()
                .to_string(),
        ],
        allow_hierarchical_const: false,
        include_dirs: vec![
            root.join("benchmark/Liveness/opentitan-fpv/upstream/hw/ip/prim/rtl")
                .display()
                .to_string(),
        ],
        defines: vec!["FORMAL_LFSR_RETURN".into()],
        top_modules: vec!["prim_lfsr".into()],
        parameters: vec![format!("LfsrDw={width}")],
    }
}

#[test]
fn real_lfsr_builds_closed_form_updates_and_native_queries() {
    for width in [8, 32] {
        let design = lower(&lfsr(width)).unwrap().design;
        let system = TransitionSystem::from_design(&design).unwrap();
        let q = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_q")
            .unwrap();
        assert!(system.updates.iter().any(|u| u.signal == q.id));
        let d = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_d")
            .unwrap();
        assert!(system.combinational.contains_key(&d.id));
        let query = Query::new(&[system.relation], &[]).unwrap();
        let answer = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil")))
            .unwrap()
            .check(&query)
            .unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
    }
}

fn signal(design: &Design, name: &str) -> SignalId {
    design.signals().iter().find(|s| s.name == name).unwrap().id
}

fn input(system: &TransitionSystem, id: SignalId) -> (Logic, Logic) {
    let i = system.inputs.iter().find(|i| i.signal == id).unwrap();
    (i.before.clone(), i.sampled.clone())
}

#[test]
fn inside_and_casez_match_their_four_state_truth_tables() {
    use vigil::symbolic::transition::{InputDomain, TransitionOptions};
    let d = lower(&request("symbolic_inside")).unwrap().design;
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        TransitionOptions {
            input_domain: InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let (_, v) = input(&s, signal(&d, "v"));
    let f = &mut s.formula;
    let mut correct = f.boolean(true);
    // Enumerate all 64 three-bit four-state inputs. Expected values come from
    // the truth table, not from the symbolic wildcard or comparison operators.
    for row in 0u64..64 {
        let digits = [(row >> 4) & 3, (row >> 2) & 3, row & 3];
        let mut value = BitVector::zero(BitWidth::new(3).unwrap());
        for (index, digit) in digits.into_iter().rev().enumerate() {
            match digit {
                1 => value.value[0] |= 1 << index,
                2 => value.x_mask[0] |= 1 << index,
                3 => value.z_mask[0] |= 1 << index,
                _ => (),
            }
        }
        let arg = f
            .logic_constant(&value, &d.signal(signal(&d, "v")).ty)
            .unwrap();
        let row_guard = f.same_value(v.clone(), arg);
        let member = if digits[0] == 0 || digits[2] == 0 {
            Some(0)
        } else if digits[0] == 1 && digits[2] == 1 {
            Some(1)
        } else {
            None
        };
        let known = digits.iter().all(|&digit| digit < 2);
        let n = value.value[0];
        let branch = if member == Some(1) {
            1
        } else if known && n >= 4 {
            2
        } else {
            0
        };
        // 1?0 precedes x?0. A Z in the high bit matches both labels.
        let z_branch = match (digits[0], digits[2]) {
            (1 | 3, 0 | 3) => 1,
            (2, 0 | 3) => 2,
            _ => 0,
        };
        for (name, expected) in [
            ("member", member),
            ("in_range", known.then_some(u64::from(n >= 5))),
            ("at_most", known.then_some(u64::from(n >= 4))),
            ("at_least", known.then_some(u64::from((1..=3).contains(&n)))),
            ("branch", Some(branch)),
            ("from_function", Some(branch)),
            ("z_branch", Some(z_branch)),
            ("z_function", Some(z_branch)),
        ] {
            let result = s.combinational[&signal(&d, name)].clone();
            let expected = match expected {
                Some(n) => f.logic_known(result.width(), n, false),
                None => f.logic_x(result.width(), false),
            };
            let same = f.same_value(result, expected);
            let other_row = f.not(row_guard.clone());
            let ok = f.or(other_row, same);
            correct = f.and(correct, ok);
        }
    }
    prove(f, &[s.relation], correct);
}

#[test]
fn nba_reads_old_values_last_write_wins_and_reset_and_stutter_are_preserved() {
    let design = lower(&request("symbolic_step")).unwrap().design;
    let mut s = TransitionSystem::from_design(&design).unwrap();
    let q = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "q"))
        .unwrap()
        .clone();
    let previous = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "previous"))
        .unwrap()
        .clone();
    let (clk0, clk1) = input(&s, signal(&design, "clk"));
    let (rst0, rst1) = input(&s, signal(&design, "rst_n"));
    let (en0, en1) = input(&s, signal(&design, "enable"));
    let (data0, data1) = input(&s, signal(&design, "data"));
    let mut premises = vec![s.relation.clone()];
    for (a, v) in [
        (clk0.clone(), 0),
        (clk1.clone(), 1),
        (rst0.clone(), 1),
        (rst1.clone(), 1),
        (en0.clone(), 1),
        (en1.clone(), 1),
        (data0.clone(), 0),
        (data1.clone(), 0),
        (q.before.clone(), 7),
    ] {
        premises.push(known_eq(&mut s.formula, a, v));
    }
    let q_next = known_eq(&mut s.formula, q.after.clone(), 8);
    let old_read = known_eq(&mut s.formula, previous.after, 7);
    let correct = s.formula.and(q_next, old_read);
    prove(&s.formula, &premises, correct);
    let mut premises = vec![s.relation.clone()];
    for (a, v) in [
        (clk0.clone(), 0),
        (clk1.clone(), 1),
        (rst0.clone(), 1),
        (rst1.clone(), 1),
        (en0.clone(), 1),
        (en1.clone(), 1),
        (data0.clone(), 15),
        (data1.clone(), 15),
        (q.before.clone(), 7),
    ] {
        premises.push(known_eq(&mut s.formula, a, v));
    }
    let last_write = known_eq(&mut s.formula, q.after.clone(), 15);
    prove(&s.formula, &premises, last_write);
    let mut premises = vec![s.relation.clone()];
    for (a, v) in [
        (clk0.clone(), 0),
        (clk1.clone(), 0),
        (rst0.clone(), 1),
        (rst1.clone(), 0),
        (en0.clone(), 0),
        (en1.clone(), 0),
        (data0.clone(), 0),
        (data1.clone(), 0),
    ] {
        premises.push(known_eq(&mut s.formula, a, v));
    }
    let reset = known_eq(&mut s.formula, q.after.clone(), 0);
    prove(&s.formula, &premises, reset);
    let mut premises = vec![s.relation];
    for (a, v) in [
        (clk0, 1),
        (clk1, 0),
        (rst0, 1),
        (rst1, 1),
        (en0, 0),
        (en1, 0),
        (data0, 0),
        (data1, 0),
    ] {
        premises.push(known_eq(&mut s.formula, a, v));
    }
    let hold = s.formula.same_value(q.after, q.before);
    prove(&s.formula, &premises, hold);
}

#[test]
fn real_lfsr_next_state_matches_independent_eight_bit_recurrence() {
    let design = lower(&lfsr(8)).unwrap().design;
    let mut s = TransitionSystem::from_design(&design).unwrap();
    let q = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "lfsr_q"))
        .unwrap()
        .clone();
    let mut premises = vec![s.relation.clone(), s.formula.is_known(q.before.clone())];
    for (name, old, new) in [
        ("clk_i", 0, 1),
        ("rst_ni", 1, 1),
        ("lfsr_en_i", 1, 1),
        ("seed_en_i", 0, 0),
        ("seed_i", 0, 0),
        ("entropy_i", 0, 0),
    ] {
        let (a, b) = input(&s, signal(&design, name));
        premises.push(known_eq(&mut s.formula, a, old));
        premises.push(known_eq(&mut s.formula, b, new));
    }
    // Independent host-integer truth table, not the symbolic arithmetic implementation.
    let mut correct = s.formula.boolean(false);
    for value in 0..256 {
        let next = if value == 0 {
            1
        } else {
            (value >> 1) ^ if value & 1 != 0 { 0xb8 } else { 0 }
        };
        let pre = known_eq(&mut s.formula, q.before.clone(), value);
        let post = known_eq(&mut s.formula, q.after.clone(), next);
        let row = s.formula.and(pre, post);
        correct = s.formula.or(correct, row);
    }
    prove(&s.formula, &premises, correct);
}

#[test]
fn input_expression_edges_use_settled_values_before_clocked_writes() {
    use vigil::symbolic::transition::{InputDomain, TransitionOptions};
    let design = lower(&request("input_event")).unwrap().design;
    let mut s = TransitionSystem::with_options(
        &design,
        &[],
        TransitionOptions {
            input_domain: InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let (clk0, clk1) = input(&s, signal(&design, "clk"));
    let (rst0, rst1) = input(&s, signal(&design, "reset_n"));
    let (z0, z1) = input(&s, signal(&design, "zeroize"));
    let (_, d) = input(&s, signal(&design, "d"));
    let f = &mut s.formula;
    assert_eq!(s.updates.len(), 2);
    // clk, reset_n and zeroize traces, data, old register, expected new register.
    // 2 denotes X; 1 -> X triggers negedge, while if (!X) takes the else arm.
    for (clk, rst, z, data, previous, expected) in [
        ([0, 0], [1, 1], [0, 1], 1, 1, 0), // zeroize alone asserts reset
        ([0, 0], [0, 1], [0, 1], 0, 1, 1), // both operands change; reset stays low
        ([0, 0], [1, 1], [1, 0], 0, 1, 1), // deassertion is not a negedge
        ([0, 1], [1, 1], [0, 0], 1, 0, 1), // ordinary clock capture
        ([0, 0], [1, 1], [0, 2], 0, 1, 0), // four-state derived edge
    ] {
        let mut premises = vec![s.relation.clone()];
        for (v, n) in [
            (&clk0, clk[0]),
            (&clk1, clk[1]),
            (&rst0, rst[0]),
            (&rst1, rst[1]),
            (&z0, z[0]),
            (&z1, z[1]),
            (&d, data),
        ] {
            let val = if n == 2 {
                f.logic_x(1, false)
            } else {
                f.logic_known(1, n, false)
            };
            premises.push(f.same_value(v.clone(), val));
        }
        let mut correct = f.boolean(true);
        for u in &s.updates {
            premises.push(known_eq(f, u.before.clone(), previous));
            let ok = known_eq(f, u.after.clone(), expected);
            correct = f.and(correct, ok);
        }
        prove(f, &premises, correct);
    }
}

#[test]
fn divided_clock_has_a_finite_delta_relation() {
    let mut r = request("symbolic_rejections");
    r.top_modules = vec!["step_derived_clock".into()];
    TransitionSystem::from_design(&lower(&r).unwrap().design).unwrap();
}

#[test]
fn unsupported_execution_never_publishes_a_transition_system() {
    for (top, reason) in [
        ("step_latch_feedback", "incomplete combinational read"),
        ("step_initial", "initial process nonblocking"),
        ("step_multiwriter", "multiple procedural writers"),
    ] {
        let mut r = request("symbolic_rejections");
        r.top_modules = vec![top.into()];
        let design = lower(&r).unwrap().design;
        let error = TransitionSystem::from_design(&design).unwrap_err();
        assert!(error.to_string().contains(reason), "{top}: {error}");
    }
}

#[test]
fn multibit_conditions_local_substitution_casts_and_dynamic_selection() {
    let design = lower(&request("symbolic_expressions")).unwrap().design;
    let mut s = TransitionSystem::with_options(
        &design,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let q_if = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "q_if"))
        .unwrap()
        .after
        .clone();
    let q_ternary = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "q_ternary"))
        .unwrap()
        .after
        .clone();
    let q_cast = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "q_cast"))
        .unwrap()
        .after
        .clone();
    let q_select = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "q_select"))
        .unwrap()
        .after
        .clone();
    let (clk0, clk1) = input(&s, signal(&design, "clk"));
    let (c0, c1) = input(&s, signal(&design, "condition"));
    let (data0, data1) = input(&s, signal(&design, "data"));
    let (idx0, idx1) = input(&s, signal(&design, "index"));
    let mut assumptions = vec![s.relation.clone()];
    for (a, v) in [
        (clk0.clone(), 0),
        (clk1.clone(), 1),
        (data0.clone(), 14),
        (data1.clone(), 14),
        (idx0.clone(), 7),
        (idx1.clone(), 7),
    ] {
        assumptions.push(known_eq(&mut s.formula, a, v));
    }
    // condition = 2'b1x is true, despite containing an unknown bit.
    for a in [c0.clone(), c1.clone()] {
        let payload = s.formula.bits(2, 2);
        let special = s.formula.bits(2, 1);
        assumptions.push(s.formula.eq(a.payload(), payload));
        assumptions.push(s.formula.eq(a.special(), special));
    }
    let is_true = known_eq(&mut s.formula, q_if.clone(), 1);
    let extended = known_eq(&mut s.formula, q_cast, 255);
    let x = s.formula.logic_x(1, false);
    let invalid_index = s.formula.same_value(q_select, x);
    let combined = s.formula.and(is_true, extended);
    let combined = s.formula.and(combined, invalid_index);
    prove(&s.formula, &assumptions, combined);

    // condition = 2'b0x is ambiguous: procedural if takes else, ?: merges bits.
    let mut assumptions = vec![s.relation];
    for (a, v) in [
        (clk0, 0),
        (clk1, 1),
        (data0, 14),
        (data1, 14),
        (idx0, 1),
        (idx1, 1),
    ] {
        assumptions.push(known_eq(&mut s.formula, a, v));
    }
    for a in [c0, c1] {
        let payload = s.formula.bits(2, 0);
        let special = s.formula.bits(2, 1);
        assumptions.push(s.formula.eq(a.payload(), payload));
        assumptions.push(s.formula.eq(a.special(), special));
    }
    let is_false = known_eq(&mut s.formula, q_if, 0);
    let payload = s.formula.bits(4, 0);
    let special = s.formula.bits(4, 10); // x0x0, including Z/Z -> X per Table 11-20.
    let p = s.formula.eq(q_ternary.payload(), payload);
    let mask = s.formula.eq(q_ternary.special(), special);
    let eq = s.formula.and(p, mask);
    let combined = s.formula.and(is_false, eq);
    prove(&s.formula, &assumptions, combined);
}

#[test]
fn model_expressions_distinguish_source_execution_and_target_frames() {
    let design = lower(&request("symbolic_step")).unwrap().design;
    let observed = design
        .expressions
        .iter()
        .position(|e| matches!(e.kind,ExprKind::Signal(id) if id==signal(&design,"next_value")))
        .unwrap();
    let id = ExprId(observed as u32);
    let mut s = TransitionSystem::with_expressions(&design, &[id]).unwrap();
    let q = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "q"))
        .unwrap()
        .clone();
    let mut assumptions = Vec::new();
    let (old_enable, enable) = input(&s, signal(&design, "enable"));
    assumptions.push(known_eq(&mut s.formula, old_enable, 0));
    assumptions.push(known_eq(&mut s.formula, enable, 1));
    assumptions.push(known_eq(&mut s.formula, q.before, 3));
    assumptions.push(known_eq(&mut s.formula, q.after, 8));
    // Source observes disabled old inputs; execution and target observe enabled
    // step inputs, but use distinct storage frames. No transition is assumed:
    // this query checks expression substitution independently of RTL updates.
    let source = known_eq(&mut s.formula, s.pre_expressions[&id].clone(), 3);
    let execution = known_eq(&mut s.formula, s.expressions[&id].clone(), 4);
    let post = known_eq(&mut s.formula, s.post_expressions[&id].clone(), 9);
    let correct = s.formula.and(source, execution);
    let correct = s.formula.and(correct, post);
    prove(&s.formula, &assumptions, correct);
}

#[test]
fn all_four_state_edges_and_explicit_input_protocol() {
    let design = lower(&request("symbolic_step")).unwrap().design;
    let mut s = TransitionSystem::with_options(
        &design,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let (clk0, clk1) = input(&s, signal(&design, "clk"));
    let (rst0, rst1) = input(&s, signal(&design, "rst_n"));
    let (en0, en1) = input(&s, signal(&design, "enable"));
    let values = [
        s.formula.logic_known(1, 0, false),
        s.formula.logic_known(1, 1, false),
        s.formula.logic_x(1, false),
        s.formula.logic_z(1, false),
    ];
    let event = s.events[0].guard.clone();
    let mut queries = Vec::new();
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            let before = s.formula.same_value(clk0.clone(), a.clone());
            let after = s.formula.same_value(clk1.clone(), b.clone());
            let rst_a = known_eq(&mut s.formula, rst0.clone(), 1);
            let rst_b = known_eq(&mut s.formula, rst1.clone(), 1);
            let rise = (i == 0 && j != 0) || (i >= 2 && j == 1);
            let expected = s.formula.boolean(rise);
            let correct = s.formula.eq(event.clone(), expected);
            queries.push(([before, after, rst_a, rst_b], correct));
        }
    }
    for (assumptions, conclusion) in queries {
        prove(&s.formula, &assumptions, conclusion);
    }
    let assumptions = [
        known_eq(&mut s.formula, clk0, 0),
        known_eq(&mut s.formula, clk1, 1),
        known_eq(&mut s.formula, en0, 0),
        known_eq(&mut s.formula, en1, 1),
    ];
    let disallowed = s.formula.not(s.input_protocol);
    prove(&s.formula, &assumptions, disallowed);
}

#[test]
fn two_state_operands_do_not_erase_intermediate_x_and_propagated_sign_is_respected() {
    let design = lower(&request("symbolic_conversions")).unwrap().design;
    let mut s = TransitionSystem::from_design(&design).unwrap();
    let mut assumptions = vec![s.relation.clone()];
    for (name, old, new) in [
        ("clk", 0, 1),
        ("numerator", 5, 5),
        ("denominator", 0, 0),
        ("signed_small", 15, 15),
        ("unsigned_large", 1, 1),
    ] {
        let (a, b) = input(&s, signal(&design, name));
        assumptions.push(known_eq(&mut s.formula, a, old));
        assumptions.push(known_eq(&mut s.formula, b, new));
    }
    let mut correct = s.formula.boolean(true);
    for (name, expected) in [
        ("four_result", None),
        ("two_result", Some(0)),
        ("mixed_result", Some(16)),
        ("sign_only_unknown", Some(1)),
    ] {
        let after = s
            .updates
            .iter()
            .find(|u| u.signal == signal(&design, name))
            .unwrap()
            .after
            .clone();
        let expected = match expected {
            Some(v) => s.formula.logic_known(after.width(), v, after.signed()),
            None => s.formula.logic_x(after.width(), after.signed()),
        };
        let eq = s.formula.same_value(after, expected);
        correct = s.formula.and(correct, eq);
    }
    prove(&s.formula, &assumptions, correct);
}

#[test]
fn signing_then_widening_preserves_all_four_state_bit_patterns() {
    use vigil::symbolic::transition::{InputDomain, TransitionOptions};
    let d = lower(&request("symbolic_conversions")).unwrap().design;
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        TransitionOptions {
            input_domain: InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let (old, new) = input(&s, signal(&d, "clk"));
    let (_, data) = input(&s, signal(&d, "signed_small"));
    let f = &mut s.formula;
    let premises = [s.relation.clone(), known_eq(f, old, 0), known_eq(f, new, 1)];
    let mut correct = f.boolean(true);
    for (output, signed) in [("widened_unsigned", false), ("widened_signed", true)] {
        let result = &s
            .updates
            .iter()
            .find(|u| u.signal == signal(&d, output))
            .unwrap()
            .after;
        for (input_lane, output_lane) in [
            (data.payload(), result.payload()),
            (data.special(), result.special()),
        ] {
            let sign = f.extract(input_lane.clone(), 3, 3);
            let high = if signed {
                let pair = f.concat(sign.clone(), sign);
                f.concat(pair.clone(), pair)
            } else {
                f.bits(4, 0)
            };
            let expected = f.concat(high, input_lane);
            let eq = f.eq(expected, output_lane);
            correct = f.and(correct, eq);
        }
    }
    prove(f, &premises, correct);
}

#[test]
fn simultaneous_clocks_share_pre_state_and_declaration_initialization_is_separate() {
    let design = lower(&request("symbolic_multiclock")).unwrap().design;
    let mut s = TransitionSystem::from_design(&design).unwrap();
    let a = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "a"))
        .unwrap()
        .clone();
    let b = s
        .updates
        .iter()
        .find(|u| u.signal == signal(&design, "b"))
        .unwrap()
        .clone();
    let mut assumptions = vec![s.relation.clone()];
    for (name, old, new) in [("clk_a", 0, 1), ("clk_b", 1, 0)] {
        let (old_value, new_value) = input(&s, signal(&design, name));
        assumptions.push(known_eq(&mut s.formula, old_value, old));
        assumptions.push(known_eq(&mut s.formula, new_value, new));
    }
    assumptions.push(known_eq(&mut s.formula, a.before.clone(), 2));
    assumptions.push(known_eq(&mut s.formula, b.before.clone(), 9));
    let next_a = known_eq(&mut s.formula, a.after, 9);
    let next_b = known_eq(&mut s.formula, b.after, 2);
    let correct = s.formula.and(next_a, next_b);
    prove(&s.formula, &assumptions, correct);
    let default_a = known_eq(&mut s.formula, a.before, 5);
    let x = s.formula.logic_x(4, false);
    let default_b = s.formula.same_value(b.before, x);
    let defaults = s.formula.and(default_a, default_b);
    prove(&s.formula, &[s.declaration_initial], defaults);
}
