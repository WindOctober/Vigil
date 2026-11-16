use vigil::ffi::CompileRequest;
use vigil::frontend::lower;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::{
    InitialOptions, InputDomain, TransitionOptions, TransitionSystem,
};
use vigil::vir::{Design, ExprKind};

fn load(source: &str) -> Design {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    lower(&CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["dut".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    })
    .unwrap()
    .design
}

fn system(d: &Design) -> TransitionSystem {
    let expressions = d
        .expressions
        .iter()
        .enumerate()
        .filter_map(|(i, e)| {
            matches!(e.kind, ExprKind::Signal(_) | ExprKind::SampledValue(_))
                .then_some(vigil::vir::ExprId(i as u32))
        })
        .collect::<Vec<_>>();
    TransitionSystem::with_options(
        d,
        &expressions,
        TransitionOptions {
            input_domain: InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap()
}

fn eq(s: &mut TransitionSystem, value: Logic, bits: &str) -> BoolTerm {
    let expected = match bits {
        "x" => s.formula.logic_x(value.width(), value.signed()),
        "z" => s.formula.logic_z(value.width(), value.signed()),
        _ => s.formula.logic_known(
            value.width(),
            u64::from_str_radix(bits, 16).unwrap(),
            value.signed(),
        ),
    };
    s.formula.same_value(value, expected)
}

fn state(s: &TransitionSystem, d: &Design, name: &str, after: bool) -> Logic {
    let u = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == name)
        .unwrap();
    if after {
        u.after.clone()
    } else {
        u.before.clone()
    }
}

fn inputs(s: &mut TransitionSystem, d: &Design, rows: &[(&str, &str, &str)]) -> Vec<BoolTerm> {
    let mut constraints = vec![];
    for &(name, before, after) in rows {
        let i = s
            .inputs
            .iter()
            .find(|i| d.signal(i.signal).name == name)
            .unwrap()
            .clone();
        constraints.push(eq(s, i.before, before));
        constraints.push(eq(s, i.sampled, after));
    }
    constraints
}

fn prove(s: &mut TransitionSystem, premises: Vec<BoolTerm>, expected: Vec<BoolTerm>) {
    let mut correct = s.formula.boolean(true);
    for expected in expected {
        correct = s.formula.and(correct, expected);
    }
    let mut bad = premises.clone();
    bad.push(s.formula.not(correct));
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (query, expected) in [(&premises, Status::Sat), (&bad, Status::Unsat)] {
            let answer = solver.check(&Query::new(query, &[]).unwrap()).unwrap();
            assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
        }
    }
}

#[test]
fn incomplete_nested_branches_and_partial_writes_hold_previous_bits() {
    let d = load(
        r#"module dut(input logic enable, input logic [1:0] sel,
        input logic [3:0] data, output logic [7:0] q, output logic [3:0] y);
        always_comb begin
            y = data;
            if (enable) begin
                case (sel)
                    0: q[3:0] = data;
                    1: q[7:4] = data;
                endcase
            end
        end
    endmodule"#,
    );
    let mut s = system(&d);
    assert!(s.updates.iter().all(|u| d.signal(u.signal).name != "y"));
    for (enable, sel, expected) in [
        ("1", "0", "a3"),
        ("1", "1", "35"),
        ("1", "2", "a5"),
        ("0", "0", "a5"),
        ("x", "0", "a5"),
        ("z", "1", "a5"),
    ] {
        let mut premises = inputs(
            &mut s,
            &d,
            &[
                ("enable", "0", enable),
                ("sel", sel, sel),
                ("data", "0", "3"),
            ],
        );
        premises.push(s.relation.clone());
        let before = state(&s, &d, "q", false);
        premises.push(eq(&mut s, before, "a5"));
        let after = state(&s, &d, "q", true);
        let expected = eq(&mut s, after, expected);
        prove(&mut s, premises, vec![expected]);
    }
}

#[test]
fn cascaded_latches_settle_in_dependency_order_and_preserve_xz() {
    let d = load(
        r#"module dut(input logic a, b, input logic [3:0] data,
        output logic [3:0] q, r);
        always_latch if (b) r = q;
        always_comb if (a) q = data;
    endmodule"#,
    );
    let mut s = system(&d);
    for (a, b, data, q, r) in [
        ("1", "1", "z", "z", "z"),
        ("1", "0", "x", "x", "7"),
        ("0", "1", "9", "2", "2"),
    ] {
        let mut premises = inputs(
            &mut s,
            &d,
            &[("a", "0", a), ("b", "0", b), ("data", "0", data)],
        );
        premises.push(s.relation.clone());
        for (name, value) in [("q", "2"), ("r", "7")] {
            let before = state(&s, &d, name, false);
            premises.push(eq(&mut s, before, value));
        }
        let mut expected = vec![];
        for (name, value) in [("q", q), ("r", r)] {
            let after = state(&s, &d, name, true);
            expected.push(eq(&mut s, after, value));
        }
        prove(&mut s, premises, expected);
    }
}

#[test]
fn register_sampling_precedes_nba_driven_latch_settling() {
    let d = load(
        r#"module dut(input bit clk, enable, input logic [3:0] data,
        output logic [3:0] q, latched, sampled);
        always_comb if (enable) latched = q;
        always_ff @(posedge clk) begin q <= data; sampled <= latched; end
    endmodule"#,
    );
    let mut s = system(&d);
    let mut premises = inputs(
        &mut s,
        &d,
        &[("clk", "0", "1"), ("enable", "1", "1"), ("data", "9", "9")],
    );
    premises.push(s.relation.clone());
    for name in ["q", "latched"] {
        let before = state(&s, &d, name, false);
        premises.push(eq(&mut s, before, "2"));
    }
    let mut expected = vec![];
    for (name, value) in [("q", "9"), ("latched", "9"), ("sampled", "2")] {
        let after = state(&s, &d, name, true);
        expected.push(eq(&mut s, after, value));
    }
    prove(&mut s, premises, expected);
}

#[test]
fn input_only_steps_preserve_distinct_source_execution_and_target_frames() {
    let d = load(
        r#"module dut(input logic enable, input logic [3:0] data,
        output logic [3:0] q, output wire [3:0] echo);
        always_comb if (enable) q = data;
        assign echo = q;
    endmodule"#,
    );
    let mut s = system(&d);
    let id = d
        .expressions
        .iter()
        .position(|e| {
            matches!(e.kind,
        ExprKind::Signal(id) if d.signal(id).name == "q")
        })
        .unwrap();
    let id = vigil::vir::ExprId(id as u32);
    let mut premises = inputs(&mut s, &d, &[("enable", "0", "1"), ("data", "3", "9")]);
    premises.push(s.relation.clone());
    let q = state(&s, &d, "q", false);
    premises.push(eq(&mut s, q, "3"));
    let before = s.pre_expressions[&id].clone();
    let execution = s.expressions[&id].clone();
    let after = s.post_expressions[&id].clone();
    let expected = vec![
        eq(&mut s, before, "3"),
        eq(&mut s, execution, "9"),
        eq(&mut s, after, "9"),
    ];
    prove(&mut s, premises, expected);
}

#[test]
fn initialization_settles_latches_without_replacing_sample_defaults() {
    let d = load(
        r#"module dut(input bit clk, enable, input logic [3:0] data);
        logic [3:0] q = 4'h5;
        always_comb if (enable) q = data;
        A: assert property (@(posedge clk) $stable(q));
    endmodule"#,
    );
    let mut s = system(&d);
    let initial = s
        .initial_state(&d, &InitialOptions::default())
        .unwrap()
        .predicate;
    for (enable, value) in [("0", "5"), ("1", "9")] {
        let mut premises = inputs(
            &mut s,
            &d,
            &[("enable", enable, enable), ("data", "9", "9")],
        );
        premises.push(initial.clone());
        let q = state(&s, &d, "q", false);
        let expected = eq(&mut s, q, value);
        let history = s.histories[0].before.clone();
        let default = eq(&mut s, history, "5");
        prove(&mut s, premises, vec![expected, default]);
    }
}

#[test]
fn latch_history_samples_source_value_not_post_execution_value() {
    let d = load(
        r#"module dut(input bit clk, enable, input logic [3:0] data,
        output logic [3:0] q, latched);
        always_comb if (enable) latched = q;
        always_ff @(posedge clk) q <= data;
        A: assert property (@(posedge clk) $stable(latched));
    endmodule"#,
    );
    let mut s = system(&d);
    let mut premises = inputs(
        &mut s,
        &d,
        &[("clk", "0", "1"), ("enable", "1", "1"), ("data", "9", "9")],
    );
    premises.push(s.relation.clone());
    for name in ["q", "latched"] {
        let before = state(&s, &d, name, false);
        premises.push(eq(&mut s, before, "2"));
    }
    let after = state(&s, &d, "latched", true);
    let history = s.histories[0].after.clone();
    let expected = vec![eq(&mut s, after, "9"), eq(&mut s, history, "2")];
    prove(&mut s, premises, expected);
}

#[test]
fn feedback_and_clocked_latch_races_are_not_silently_ordered() {
    for (source, reason) in [
        (
            "module dut(input logic en, output logic q); always_comb if(en) q = ~q; endmodule",
            "incomplete combinational read",
        ),
        (
            "module dut(input logic clk, d, output logic q, r); always_comb if(clk) q = d; always_ff @(posedge clk) r <= q; endmodule",
            "active-region scheduling",
        ),
        (
            "module dut(input logic clk, en, d, output logic q, r, l); always_comb if(en) l = q; always @(posedge clk) begin q = d; r <= l; end endmodule",
            "blocking write",
        ),
    ] {
        let d = load(source);
        let error = TransitionSystem::from_design(&d).unwrap_err();
        assert!(error.to_string().contains(reason), "{error}");
    }
}
