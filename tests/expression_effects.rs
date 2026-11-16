use vigil::ffi::CompileRequest;
use vigil::frontend::lower;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::{InputDomain, TransitionOptions, TransitionSystem};
use vigil::vir::Design;

fn load(source: &str) -> Design {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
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

fn system(d: &Design) -> TransitionSystem {
    TransitionSystem::with_options(
        d,
        &[],
        TransitionOptions {
            input_domain: InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap()
}

fn literal(s: &mut TransitionSystem, v: &Logic, bits: u64, special: u64) -> Logic {
    let mut f = s.formula.clone();
    // Test vectors use known integers or an all-X/all-Z value.
    match special {
        0 => f.logic_known(v.width(), bits, v.signed()),
        1 => f.logic_x(v.width(), v.signed()),
        2 => f.logic_z(v.width(), v.signed()),
        _ => unreachable!(),
    }
}

fn row(d: &Design, inputs: &[(&str, u64, u64)], expected: &[(&str, u64, u64)]) {
    let mut s = system(d);
    let clk = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "clk")
        .unwrap()
        .clone();
    let zero = s.formula.logic_known(1, 0, false);
    let one = s.formula.logic_known(1, 1, false);
    let mut premises = vec![
        s.relation.clone(),
        s.formula.same_value(clk.before, zero),
        s.formula.same_value(clk.sampled, one),
    ];
    for &(name, bits, special) in inputs {
        let v = s
            .inputs
            .iter()
            .find(|i| d.signal(i.signal).name == name)
            .unwrap()
            .sampled
            .clone();
        let expected = literal(&mut s, &v, bits, special);
        premises.push(s.formula.same_value(v, expected));
    }
    let mut correct = s.formula.boolean(true);
    for &(name, bits, special) in expected {
        let value = s
            .updates
            .iter()
            .find(|u| d.signal(u.signal).name == name)
            .unwrap()
            .after
            .clone();
        let expected = literal(&mut s, &value, bits, special);
        let equal = s.formula.same_value(value, expected);
        correct = s.formula.and(correct, equal);
    }
    let mut bad = premises.clone();
    bad.push(s.formula.not(correct));
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (assertions, status) in [(&premises, Status::Sat), (&bad, Status::Unsat)] {
            let answer = solver.check(&Query::new(assertions, &[]).unwrap()).unwrap();
            assert_eq!(
                answer.status, status,
                "{backend:?}: {answer:?}; inputs={inputs:?}"
            );
        }
    }
}

#[test]
fn assignment_values_updates_and_nba_rhs_share_the_current_state() {
    let d = load(
        r#"module test(input logic clk);
        logic [3:0] i, a, b, c, d, e, f;
        always @(posedge clk) begin
            i = 1;
            a = i++;
            b = ++i;
            c = (d = 4'd5) + 4'd1;
            e <= i++;
            f = i;
            if ((i = 4'd7)) d = i;
        end
    endmodule"#,
    );
    row(
        &d,
        &[],
        &[
            ("i", 7, 0),
            ("a", 1, 0),
            ("b", 3, 0),
            ("c", 6, 0),
            ("d", 7, 0),
            ("e", 3, 0),
            ("f", 4, 0),
        ],
    );
}

#[test]
fn logical_short_circuit_keeps_effects_only_on_evaluated_operands() {
    let d = load(
        r#"module test(input logic clk, gate);
        logic [3:0] a, b, c;
        logic ra, rb, rc;
        always @(posedge clk) begin
            a = 0; b = 0; c = 0;
            ra = gate && (++a);
            rb = gate || (++b);
            rc = gate -> (++c);
        end
    endmodule"#,
    );
    for (bits, special, a, b, c) in [
        (0, 0, 0, 1, 0),
        (1, 0, 1, 0, 1),
        (0, 1, 1, 1, 1),
        (0, 2, 1, 1, 1),
    ] {
        row(
            &d,
            &[("gate", bits, special)],
            &[
                ("a", a, 0),
                ("b", b, 0),
                ("c", c, 0),
                ("rb", 1, 0),
                ("rc", 1, 0),
            ],
        );
    }
}

#[test]
fn conditional_unknown_evaluates_both_independent_effects_but_known_selects_one() {
    let d = load(
        r#"module test(input logic clk, gate);
        logic [3:0] a, b, result;
        always @(posedge clk) begin
            a = 0; b = 0;
            result = gate ? ++a : ++b;
        end
    endmodule"#,
    );
    for (bits, special, a, b) in [(0, 0, 0, 1), (1, 0, 1, 0), (0, 1, 1, 1), (0, 2, 1, 1)] {
        row(
            &d,
            &[("gate", bits, special)],
            &[("a", a, 0), ("b", b, 0), ("result", 1, 0)],
        );
    }
}

#[test]
fn selected_writes_capture_side_effecting_indices_exactly_once() {
    let d = load(
        r#"module test(input logic clk);
        logic [3:0] q, r, i, old;
        always @(posedge clk) begin
            q = 0; r = 0; i = 1;
            q[i++] <= 1'b1;
            r[i++] += 1'b1;
            old = q;
        end
    endmodule"#,
    );
    row(
        &d,
        &[],
        &[("q", 2, 0), ("r", 4, 0), ("i", 3, 0), ("old", 0, 0)],
    );
}

#[test]
fn case_subject_and_labels_execute_in_source_order_and_stop_at_first_match() {
    let d = load(
        r#"module test(input logic clk, input logic [3:0] choice);
        logic [3:0] i, q, subject_calls;
        always @(posedge clk) begin
            i = 0; subject_calls = 0;
            case ((subject_calls = subject_calls + 1) + choice - 1)
                i++, i++: q = 4'd8;
                i++: q = 4'd9;
                default: q = 4'd10;
            endcase
        end
    endmodule"#,
    );
    for (choice, i, q) in [(0, 1, 8), (1, 2, 8), (2, 3, 9), (3, 3, 10)] {
        row(
            &d,
            &[("choice", choice, 0)],
            &[("i", i, 0), ("q", q, 0), ("subject_calls", 1, 0)],
        );
    }
}

#[test]
fn effects_in_initial_and_combinational_statements_are_not_lost() {
    let d = load(
        r#"module test(input logic clk, input logic [3:0] data);
        logic [3:0] q, r, comb, tmp;
        initial begin q = (r = 4'd3); r++; end
        always_comb begin tmp = data; comb = ++tmp; end
        always @(posedge clk) q <= comb;
    endmodule"#,
    );
    row(&d, &[("data", 4, 0)], &[("q", 5, 0)]);
    let mut s = system(&d);
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    let mut correct = s.formula.boolean(true);
    for (name, bits) in [("q", 3), ("r", 4)] {
        let before = s
            .updates
            .iter()
            .find(|u| d.signal(u.signal).name == name)
            .unwrap()
            .before
            .clone();
        let value = literal(&mut s, &before, bits, 0);
        let eq = s.formula.same_value(before, value);
        correct = s.formula.and(correct, eq);
    }
    let bad = s.formula.not(correct);
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (roots, status) in [
            (vec![initial.clone()], Status::Sat),
            (vec![initial.clone(), bad.clone()], Status::Unsat),
        ] {
            assert_eq!(
                solver
                    .check(&Query::new(&roots, &[]).unwrap())
                    .unwrap()
                    .status,
                status
            );
        }
    }
}

#[test]
fn initial_branch_constraints_and_selector_effects_do_not_leak_into_running_steps() {
    let d = load(
        r#"module test(input logic clk, choose, input logic [3:0] data);
        logic [3:0] q = 1;
        logic [1:0] index = 0;
        initial begin
            if (choose) begin
                q[index++] = 1'b1;
                assume(data == 3);
            end else begin
                q[index++] = 1'b0;
                assume(data == 5);
            end
        end
        always @(posedge clk) q <= data;
        endmodule"#,
    );
    let mut s = system(&d);
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    let input = |name: &str| {
        s.inputs
            .iter()
            .find(|i| d.signal(i.signal).name == name)
            .unwrap()
            .clone()
    };
    let clk = input("clk");
    let choose = input("choose");
    let data = input("data");
    let q = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "q")
        .unwrap()
        .clone();
    let index = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "index")
        .unwrap()
        .clone();
    let f = &mut s.formula;
    for (selected, required) in [(0, 5), (1, 3)] {
        let choice = f.logic_known(1, selected, false);
        let choice = f.same_value(choose.before.clone(), choice);
        let value = f.logic_known(4, required, false);
        let allowed = f.same_value(data.before.clone(), value);
        let mut premises = vec![
            initial.clone(),
            s.relation.clone(),
            choice.clone(),
            allowed.clone(),
        ];
        for (actual, width, bits) in [
            (clk.before.clone(), 1, 0),
            (clk.sampled.clone(), 1, 1),
            (data.sampled.clone(), 4, 9),
        ] {
            let value = f.logic_known(width, bits, false);
            premises.push(f.same_value(actual, value));
        }
        let mut correct = f.boolean(true);
        for (actual, width, bits) in [
            (q.before.clone(), 4, selected),
            (index.before.clone(), 2, 1),
            (q.after.clone(), 4, 9),
            (index.after.clone(), 2, 1),
        ] {
            let value = f.logic_known(width, bits, false);
            let same = f.same_value(actual, value);
            correct = f.and(correct, same);
        }
        let mut wrong_update = premises.clone();
        wrong_update.push(f.not(correct));
        let wrong_initial = vec![initial.clone(), choice, f.not(allowed)];
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let solver = Portfolio::new(config).unwrap();
            for (assertions, expected) in [
                (&premises, Status::Sat),
                (&wrong_update, Status::Unsat),
                (&wrong_initial, Status::Unsat),
            ] {
                let answer = solver.check(&Query::new(assertions, &[]).unwrap()).unwrap();
                assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
            }
        }
    }
}

#[test]
fn ambiguous_operand_order_and_hidden_cross_process_writes_are_rejected() {
    for body in [
        "q = i++ + i;",
        "q[i++] = i[0];",
        "q = gate ? i++ : i++;",
        "q = {i++, i};",
    ] {
        let d = load(&format!(
            "module test(input logic clk, gate); logic [3:0] i, q; always @(posedge clk) begin i=0; {body} end endmodule"
        ));
        let error = TransitionSystem::with_options(
            &d,
            &[],
            TransitionOptions {
                input_domain: InputDomain::FourState,
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            error.to_string().contains("order-dependent"),
            "{body}: {error}"
        );
    }
    let d = load(
        r#"module test(input logic clk);
        logic [3:0] i, q, r;
        always @(posedge clk) q[i++] <= 1'b1;
        always @(posedge clk) r <= i;
    endmodule"#,
    );
    let error = TransitionSystem::from_design(&d).unwrap_err();
    assert!(error.to_string().contains("cross-process"), "{error}");
}

#[test]
fn effectful_rtl_expressions_cannot_be_reused_as_pure_observations() {
    let d = load(
        r#"module test(input logic clk);
        logic [3:0] i, q;
        always @(posedge clk) q <= i++;
    endmodule"#,
    );
    let update = d
        .expressions
        .iter()
        .position(|e| matches!(e.kind, vigil::vir::ExprKind::Update { .. }))
        .unwrap();
    let error =
        TransitionSystem::with_expressions(&d, &[vigil::vir::ExprId(update.try_into().unwrap())])
            .unwrap_err();
    assert!(error.to_string().contains("pure observation"), "{error}");
}

#[test]
fn binary_condition_selects_conflicting_arms_without_executing_both() {
    let d = load(
        r#"module test(input logic clk, input bit gate);
        logic [3:0] i, q;
        always @(posedge clk) begin
            i = 4'd7;
            q = gate ? i++ : --i;
        end
    endmodule"#,
    );
    row(&d, &[("gate", 0, 0)], &[("i", 6, 0), ("q", 6, 0)]);
    row(&d, &[("gate", 1, 0)], &[("i", 8, 0), ("q", 7, 0)]);
}
