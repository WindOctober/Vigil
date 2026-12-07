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

#[test]
fn inside_evaluates_subject_once_and_rejects_effectful_candidates() {
    let module = |expr: &str| {
        format!(
            "module test(input logic clk, input logic [3:0] data,
        output logic hit, output logic [3:0] next_value);
        always @(posedge clk) begin
            automatic logic [3:0] temp = data;
            hit <= {expr};
            next_value <= temp;
        end endmodule"
        )
    };
    let d = load(&module("(temp++) inside {4'd0, [4'd4:4'd5]}"));
    row(
        &d,
        &[("data", 4, 0)],
        &[("hit", 1, 0), ("next_value", 5, 0)],
    );

    let d = load(&module("data inside {data, (temp++)}"));
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(err.contains("side effects"), "{err}");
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
fn enum_methods_walk_declaration_order_and_evaluate_only_value_operands() {
    let d = load(
        r#"
        module test(input bit clk, input logic [2:0] code, input bit [31:0] n,
                    output logic [2:0] f, l, step, back, reverse_n,
                    output bit [2:0] two_state_step, output bit member,
                    output int evaluations);
            typedef enum logic [2:0] {A=5, B=1, C=3} e_t;
            typedef enum bit [2:0] {D=5, E=1, F=3} b_t;
            always @(posedge clk) begin
                automatic e_t e = e_t'(code);
                automatic b_t b = b_t'(code);
                automatic int calls = 0;
                f <= (e_t'(calls++)).first();
                l <= e.last();
                step <= (e_t'(code + 3'(calls++))).next();
                back <= e.prev();
                reverse_n <= e.prev(n);
                two_state_step <= b.next(4);
                evaluations <= calls;
                member = 0;
                for (int i = 0, e_t t = t.first(); i < t.num(); i++, t = t.next())
                    member |= (e === t);
            end
        endmodule"#,
    );
    for (code, special, step, back, rev, two, member, invalid) in [
        (5, 0, 1, 3, 3, 1, 1, 0),
        (3, 0, 5, 1, 1, 5, 1, 0),
        (0, 0, 0, 0, 0, 0, 0, 1),
        (0, 2, 0, 0, 0, 0, 0, 1),
    ] {
        // 2^32-3 = 1 modulo 3. Detects accidental signed 32-bit arithmetic.
        row(
            &d,
            &[("code", code, special), ("n", 0xffff_fffd, 0)],
            &[
                ("f", 5, 0),
                ("l", 3, 0),
                ("step", step, invalid),
                ("back", back, invalid),
                ("reverse_n", rev, invalid),
                ("two_state_step", two, 0),
                ("member", member, 0),
                ("evaluations", 1, 0),
            ],
        );
    }
}

#[test]
fn foreach_visits_fixed_dimensions_in_declaration_order_with_signed_indices() {
    let d = load(
        r#"module test(input logic clk, input logic [2:-1] bits, input logic words[-1:2]);
        logic [7:0] down, up, strides;
        always @(posedge clk) begin
            down = 0;
            foreach (bits[i]) down = {down[5:0], i[1:0]};
            up = 0;
            foreach (words[i]) up = {up[5:0], i[1:0]};
            strides = 0;
            for (int i = -1; i < 3; i += 2) strides = {strides[5:0], i[1:0]};
            for (int i = 2; i >= 0; i -= 2) strides = {strides[5:0], i[1:0]};
        end
        endmodule"#,
    );
    row(
        &d,
        &[],
        &[("down", 0x93, 0), ("up", 0xc6, 0), ("strides", 0xd8, 0)],
    );
}

#[test]
fn for_retains_the_last_condition_effect_and_does_not_enter_on_x() {
    let d = load(
        r#"module test(input bit clk, output int j, iterations);
        always @(posedge clk) begin
            iterations = 0;
            for (j=0; j++ < 2; j++) iterations++;
            for (; 1'bx; ) iterations = 99;
        end
    endmodule"#,
    );
    row(&d, &[], &[("iterations", 1, 0), ("j", 3, 0)]);
}

#[test]
fn rtl_call_unrolls_one_shared_body_against_each_actual_configuration() {
    let d = load(
        r#"
        package pkg;
            typedef struct packed {logic [2:0] rules; logic spare;} cfg_t;
            function automatic logic [3:0] scan(cfg_t cfg, logic [3:0] data);
                logic [3:0] seen;
                seen = '0;
                for (int unsigned i=0; i<cfg.rules; i++) seen[i] = data[i];
                return seen;
            endfunction
        endpackage
        module test(input logic clk, input logic [3:0] data, input bit spare);
            logic [3:0] none, three;
            always @(posedge clk) begin
                none <= pkg::scan({3'd0,spare}, data);
                three <= pkg::scan({3'd3,spare}, data);
            end
        endmodule"#,
    );
    row(&d, &[("data", 13, 0)], &[("none", 0, 0), ("three", 5, 0)]);
}

#[test]
fn calls_with_global_effects_are_not_silently_treated_as_pure() {
    for body in ["return counter;", "counter++; return n;"] {
        let d = load(&format!(
            "module test(input bit clk, input int n, output int q);
            int counter;
            function automatic int f(int n); {body} endfunction
            function automatic int g(int n); return f(n); endfunction
            always @(posedge clk) q <= g(n);
            endmodule"
        ));
        let err = TransitionSystem::with_expressions(&d, &[]).unwrap_err();
        assert!(err.to_string().contains("nonlocal storage"), "{err}");
    }
}

#[test]
fn imported_cva6_execute_regions_use_the_instance_config_and_symbolic_address() {
    let includes = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("benchmark/Liveness/autosva-cva6/upstream/include");
    let dir = tempfile::tempdir().unwrap();
    let wrapper = dir.path().join("test.sv");
    std::fs::write(
        &wrapper,
        r#"
        module test(input bit clk, input bit [63:0] address);
            import ariane_pkg::*;
            logic mismatch;
            always @(posedge clk) mismatch <= is_inside_execute_regions('0, address) ||
                (is_inside_execute_regions(ArianeDefaultConfig, address) !=
                (address < 'h1000 || (address >= 'h10000 && address < 'h20000) ||
                 (address >= 'h80000000 && address < 'hc0000000)));
        endmodule"#,
    )
    .unwrap();
    let loaded = lower(&CompileRequest {
        source_files: [
            includes.join("riscv_pkg.sv"),
            includes.join("../src/riscv-dbg/src/dm_pkg.sv"),
            includes.join("ariane_pkg.sv"),
            wrapper,
        ]
        .map(|p| p.display().to_string())
        .into(),
        include_dirs: vec![includes.display().to_string()],
        top_modules: vec!["test".into()],
        allow_hierarchical_const: false,
        defines: vec![],
        parameters: vec![],
    })
    .unwrap();
    row(&loaded.design, &[], &[("mismatch", 0, 0)]);
}

#[test]
fn zero_replication_contributes_no_bits_but_still_evaluates_its_operand_once() {
    let d = load(
        r#"module test #(parameter int N = 0)(input logic clk, input logic [1:0] data);
        logic [3:0] count, packed_result;
        logic [1:0] passthrough;
        always @(posedge clk) begin
            count = 0;
            packed_result <= {{N{1'b1}}, data, {N{count++}}, 2'b01, {N{1'b1}}};
            passthrough <= {{N{1'b0}}, data};
        end
        endmodule"#,
    );
    row(
        &d,
        &[("data", 2, 0)],
        &[("packed_result", 9, 0), ("count", 1, 0)],
    );
    row(
        &d,
        &[("data", 0, 2)],
        &[("passthrough", 0, 2), ("count", 1, 0)],
    );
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
fn compound_count_converts_four_state_sum_only_at_writeback() {
    let d = load(
        r#"module test(input bit clk, input logic b, output int count);
        always @(posedge clk) begin
            count = 5;
            count += b;
        end
        endmodule"#,
    );
    for (bit, special, count) in [(0, 0, 5), (1, 0, 6), (0, 1, 0), (0, 2, 0)] {
        row(&d, &[("b", bit, special)], &[("count", count, 0)]);
    }
}

#[test]
fn compound_operators_match_plain_assignments_on_four_state_operands() {
    let mut source = String::from(
        "module test(input bit clk, input logic signed [3:0] a, input logic [5:0] b,
                     output bit mismatch); always @(posedge clk) begin
         automatic logic signed [3:0] q, expected; mismatch = 0;",
    );
    // With no selector effects, IEEE 1800 §11.4.1 gives a direct reference
    // expression. Case inequality checks known bits and X/Z positions alike.
    for op in [
        "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "<<<", ">>>",
    ] {
        source.push_str(&format!(
            "q = a; q {op}= b; expected = a {op} b;
             mismatch = mismatch || (q !== expected);"
        ));
    }
    source.push_str("end endmodule");
    row(&load(&source), &[], &[("mismatch", 0, 0)]);
}

#[test]
fn nested_compounds_use_their_own_place_and_bound_arithmetic_types() {
    let d = load(
        r#"module test(input bit clk, output logic [3:0] lane, i,
                        output logic signed [3:0] n, shifted, output logic result_bit);
        always @(posedge clk) begin
            lane = 4'b1010; i = 1; n = 4'sh9; shifted = -4'sd4;
            result_bit = (lane[i++] += (n /= 8'd3));
            shifted >>>= 8'd1;
        end
        endmodule"#,
    );
    // Unsigned division: 9 / 3 = 3; the selected one-bit sum truncates to zero.
    // Arithmetic shift, in contrast, keeps the signed left operand.
    row(
        &d,
        &[],
        &[
            ("lane", 8, 0),
            ("i", 2, 0),
            ("n", 3, 0),
            ("result_bit", 0, 0),
            ("shifted", 14, 0),
        ],
    );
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
fn unique_case_preserves_overlap_and_unmatched_transitions() {
    let d = load(
        r#"module test(input logic clk, a, b, sel);
        logic [1:0] q;
        always @(posedge clk) begin
            q = 3;
            unique case (sel)
                a: q = 1;
                b: q = 2;
            endcase
        end
        endmodule"#,
    );
    for (a, b, sel, special, q) in [(1, 1, 1, 0, 1), (0, 1, 1, 0, 2), (0, 1, 0, 1, 3)] {
        row(
            &d,
            &[("a", a, 0), ("b", b, 0), ("sel", sel, special)],
            &[("q", q, 0)],
        );
    }
}

#[test]
fn unique_case_rejects_side_effecting_labels_even_after_a_match() {
    let d = load(
        r#"module test(input logic clk, input logic [3:0] sel);
        logic [3:0] i, q;
        always @(posedge clk) begin
            unique case (sel)
                sel: q = 1;
                i++: q = 2;
            endcase
        end
        endmodule"#,
    );
    let error = TransitionSystem::with_expressions(&d, &[]).unwrap_err();
    assert!(error.to_string().contains("side effects"), "{error}");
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
fn diagnostic_formatting_preserves_only_the_executed_arguments_effects() {
    let d = load(
        r#"module test(input logic clk, ok, bump);
        logic [3:0] count, seen;
        always @(posedge clk) begin
            count = 2;
            assert (ok) else begin
                $stop;
                $error("%s", $sformatf("%s",
                $sformatf("old count = %0d", bump ? count++ : 0)));
            end
            seen <= count;
        end
        A: assert property (@(posedge clk) ok) else begin
            $error($sformatf("ok=%b", ok));
            $stop();
        end
    endmodule"#,
    );
    let target = d.properties().iter().find(|p| p.name == "A").unwrap();
    let contract = vigil::logic::source::SourceContract::read(&d, target.id).unwrap();
    assert!(contract.atoms.values().any(|&id| matches!(
        d.expression(id).kind, vigil::vir::ExprKind::Signal(s) if d.signal(s).name == "ok"
    )));
    for (ok, special, bump, result) in [(1, 0, 1, 2), (0, 0, 1, 3), (0, 0, 0, 2), (0, 1, 1, 3)] {
        row(
            &d,
            &[("ok", ok, special), ("bump", bump, 0)],
            &[("seen", result, 0)],
        );
    }
}

#[test]
fn diagnostic_wrappers_do_not_hide_unsupported_effects() {
    for (stmt, message) in [
        (
            r#"always @(posedge clk) $error($sformatf("%d %d", i, i++));"#,
            "order-dependent",
        ),
        (
            r#"A: assert property (@(posedge clk) ok) else $error($sformatf("%d", i++));"#,
            "side effects",
        ),
        (
            r#"always_ff @(posedge clk) $strobe("%d", i++);"#,
            "postponed scheduling",
        ),
        ("initial $strobe($urandom());", "postponed scheduling"),
        (
            "initial assume ($urandom() != 0);",
            "$urandom in a pure observation",
        ),
        (
            "function automatic int draw(); return $urandom(); endfunction initial i = draw();",
            "$urandom inside RTL function",
        ),
        (
            "always_ff @(posedge clk) i <= $urandom();",
            "$urandom is only supported during source initialization",
        ),
        (r#"always @(posedge clk) $fatal(1, "stop");"#, "termination"),
        (
            r#"A: assert property (@(posedge clk) ok) $fatal(1, "passed");"#,
            "side effects",
        ),
        (
            r#"A: assert property (@(posedge clk) ok) else $fatal(1, "%d", i++);"#,
            "side effects",
        ),
        (
            r#"always @(posedge clk) $fatal(1, $sformatf("%d", i++));"#,
            "termination",
        ),
    ] {
        let d = load(&format!(
            "module test(input logic clk, ok); int i; {stmt} endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err();
        assert!(err.to_string().contains(message), "{err}");
        if let Some(target) = d.properties().first() {
            assert!(vigil::logic::source::SourceContract::read(&d, target.id).is_err());
        }
    }
}

#[test]
fn ambiguous_operand_order_and_hidden_cross_process_writes_are_rejected() {
    for body in [
        "q = i++ + i;",
        "q[i++] = i[0];",
        "q[i++] += i;",
        "q += (q = 2);",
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
    let mut s = TransitionSystem::from_design(&d).unwrap();
    assert_eq!(s.racing_processes.len(), 2);
    let clk = s
        .inputs
        .iter()
        .find(|inp| d.signal(inp.signal).name == "clk")
        .unwrap()
        .clone();
    let i_before = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "i")
        .unwrap()
        .before
        .clone();
    let r_after = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "r")
        .unwrap()
        .after
        .clone();
    let zero = s.formula.logic_known(1, 0, false);
    let one = s.formula.logic_known(1, 1, false);
    let three = s.formula.logic_known(4, 3, false);
    let four = s.formula.logic_known(4, 4, false);
    let base = vec![
        s.relation.clone(),
        s.formula.same_value(clk.before, zero),
        s.formula.same_value(clk.sampled, one),
        s.formula.same_value(i_before, three.clone()),
    ];
    let sees_old = s.formula.same_value(r_after.clone(), three);
    let sees_new = s.formula.same_value(r_after, four);
    let either = s.formula.or(sees_old.clone(), sees_new.clone());
    let neither = s.formula.not(either);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for (extra, expected) in [
        (sees_old, Status::Sat),
        (sees_new, Status::Sat),
        (neither, Status::Unsat),
    ] {
        let mut q = base.clone();
        q.push(extra);
        let ans = solver.check(&Query::new(&q, &[]).unwrap()).unwrap();
        assert_eq!(ans.status, expected);
    }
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

#[test]
fn display_tasks_ignore_text_but_execute_active_region_operands() {
    let d = load(
        r#"module test(input bit clk, ok, output int count);
        initial begin $display; $write(); $strobe(); $displayb; $displayh; $displayo; end
        always_ff @(posedge clk) begin
            count = 3;
            $display("%m %L %s", $sformatf("%s", $sformatf("%d", count++)));
            $writeb(count); $writeh(count); $writeo(count);
            $strobeb(count); $strobeh(count); $strobeo(count);
        end
        A: assert property (@(posedge clk) ok) else begin
            $display("%m"); $write("%L"); $strobe($sformatf("%b", ok));
        end
    endmodule"#,
    );
    vigil::logic::source::SourceContract::read(&d, d.properties()[0].id).unwrap();
    row(&d, &[], &[("count", 4, 0)]);
}
