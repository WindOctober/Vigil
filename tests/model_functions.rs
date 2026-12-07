use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::TransitionSystem;

fn load(helpers: &str, expression: &str) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    lower_with_model(
        &CompileRequest {
            source_files: vec![format!(
                "{}/tests/fixtures/model_functions.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            allow_hierarchical_const: false,
            include_dirs: vec![],
            defines: vec![],
            top_modules: vec!["helper_design".into()],
            parameters: vec![],
        },
        &format!(
            r#"module Model;
        {helpers}
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        (* vig_node *) property Value; ({expression}) == 8'd0; endproperty
    endmodule"#
        ),
        "helpers.sva",
    )
}

fn value_expression(loaded: &LoweredModel) -> vigil::vir::ExprId {
    let node = loaded
        .graph
        .nodes()
        .iter()
        .find(|node| node.name == "Value")
        .unwrap();
    let vigil::vir::ExprKind::Binary {
        op: vigil::vir::BinaryOp::Equal,
        left,
        ..
    } = loaded.design.design.expression(node.predicate).kind
    else {
        panic!("expected the helper comparison");
    };
    left
}

#[test]
fn helper_case_preserves_priority_four_state_matching_and_default() {
    let loaded = load(
        r#"
        function automatic logic [7:0] choose(input logic [1:0] v);
            unique case (v)
                2'b00: return 8'h11;
                2'b00: return 8'hee;
                2'b01, 2'b10: return 8'h22;
                2'bx0: return 8'h33;
                default: return 'x;
            endcase
        endfunction
    "#,
        "choose(data)",
    )
    .unwrap();
    let expr = value_expression(&loaded);
    let system = TransitionSystem::with_options(
        &loaded.design.design,
        &[expr],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let input = system
        .inputs
        .iter()
        .find(|i| loaded.design.design.signal(i.signal).name == "data")
        .unwrap()
        .before
        .clone();
    let actual = system.pre_expressions[&expr].clone();
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (high, low, expected) in [
            (0, 0, Some(0x11)),
            (0, 1, Some(0x22)),
            (1, 0, Some(0x22)),
            (1, 1, None),
            (2, 0, Some(0x33)),
            (3, 0, None),
        ] {
            let mut f = system.formula.clone();
            let payload = f.bits(
                2,
                (if high == 3 {
                    1
                } else if high == 2 {
                    0
                } else {
                    high
                }) * 2
                    + low,
            );
            let special = f.bits(2, if high >= 2 { 2 } else { 0 });
            let p = f.eq(input.payload(), payload);
            let s = f.eq(input.special(), special);
            let premise = f.and(p, s);
            let expected = expected
                .map(|n| f.logic_known(8, n, false))
                .unwrap_or_else(|| f.logic_x(8, false));
            let equal = f.same_value(actual.clone(), expected);
            let bad = f.not(equal);
            assert_eq!(
                solver
                    .check(&Query::new(std::slice::from_ref(&premise), &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Sat
            );
            assert_eq!(
                solver
                    .check(&Query::new(&[premise, bad], &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Unsat
            );
        }
    }
}

#[test]
fn nested_calls_use_fresh_arguments_and_procedural_if_takes_else_on_unknown() {
    let loaded = load(
        r#"
        function automatic logic [7:0] outer(input logic [1:0] a);
            if (a) return inner(8'd9);
            else return inner(8'd4);
        endfunction
        function automatic logic [7:0] inner(input logic [7:0] b);
            return b + 8'd1;
        endfunction
    "#,
        "outer(data) + outer(2'b01)",
    )
    .unwrap();
    let expr = value_expression(&loaded);
    let system = TransitionSystem::with_expressions(&loaded.design.design, &[expr]).unwrap();
    let input = system
        .inputs
        .iter()
        .find(|i| loaded.design.design.signal(i.signal).name == "data")
        .unwrap()
        .before
        .clone();
    let actual = system.pre_expressions[&expr].clone();
    let mut f = system.formula;
    let unknown = f.logic_x(2, false);
    let premise = f.same_value(input, unknown);
    let fifteen = f.logic_known(8, 15, false);
    let equal = f.same_value(actual, fifteen);
    let bad = f.not(equal);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    assert_eq!(
        solver
            .check(&Query::new(&[premise, bad], &[]).unwrap())
            .unwrap()
            .status,
        Status::Unsat
    );
}

#[test]
fn model_helpers_cannot_have_side_effects_recursion_or_hidden_state_dependencies() {
    for helper in [
        "function logic [7:0] f(input logic a); return a; endfunction",
        "function automatic logic [7:0] f(output logic a); return a; endfunction",
        "function automatic logic [7:0] f(input logic a); q = 0; return a; endfunction",
        "function automatic logic [7:0] f(input logic a); return q; endfunction",
        "function automatic logic [7:0] f(input logic a); return helper_design.q; endfunction",
        "function automatic logic [7:0] f(input logic a); if (0) q = 0; return a; endfunction",
        "function automatic logic [7:0] f(input logic a); return f(a); endfunction",
        "function automatic logic [7:0] f(input logic a); #1; return a; endfunction",
        "function automatic logic [7:0] f(input logic a); static logic x; return a; endfunction",
        "function automatic logic [7:0] q(input logic a); return a; endfunction",
    ] {
        assert!(
            load(helper, "8'd1").is_err(),
            "accepted unused impure helper: {helper}"
        );
    }
}

#[test]
fn model_helpers_reject_default_arguments_even_when_unused_or_overridden() {
    for default in ["q", "2'd1"] {
        let helper = format!(
            "function automatic logic [1:0] f(input logic [1:0] a = {default}); return a; endfunction"
        );
        for expression in ["f()", "f(2'd2)", "8'd1"] {
            let error = load(&helper, expression)
                .expect_err("default arguments must be rejected during model loading");
            assert!(
                error.to_string().contains("without defaults"),
                "unexpected rejection for default={default}, expression={expression}: {error}"
            );
        }
    }
}

#[test]
fn partial_returns_and_casex_fail_closed_in_symbolic_execution() {
    for body in [
        "if (a) return 8'd1;",
        "case (a) 2'd0: return 8'd1; endcase",
        "casex (a) 2'b?0: return 8'd1; default: return 8'd2; endcase",
    ] {
        let loaded = load(
            &format!("function automatic logic [7:0] f(input logic [1:0] a); {body} endfunction"),
            "f(data)",
        )
        .unwrap();
        assert!(
            TransitionSystem::with_expressions(&loaded.design.design, &[value_expression(&loaded)])
                .is_err(),
            "accepted {body}"
        );
    }
}

#[test]
fn balanced_constant_cases_keep_first_match_and_unknown_default_semantics() {
    let mut body = String::new();
    for i in 0..4 {
        body.push_str(&format!(
            "2'd{i}: return 8'd{}; 2'd{i}: return 8'd99;",
            i + 10
        ));
    }
    let loaded = load(
        &format!(
            "function automatic logic [7:0] dense(input logic [1:0] v);
        case (v) {body} default: return 'x; endcase endfunction"
        ),
        "dense(data)",
    )
    .unwrap();
    let expr = value_expression(&loaded);
    let system = TransitionSystem::with_expressions(&loaded.design.design, &[expr]).unwrap();
    let input = system
        .inputs
        .iter()
        .find(|i| loaded.design.design.signal(i.signal).name == "data")
        .unwrap()
        .before
        .clone();
    let actual = system.pre_expressions[&expr].clone();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for i in 0..6 {
        let mut f = system.formula.clone();
        let value = match i {
            4 => f.logic_x(2, false),
            5 => f.logic_z(2, false),
            _ => f.logic_known(2, i, false),
        };
        let premise = f.same_value(input.clone(), value);
        let expected = if i < 4 {
            f.logic_known(8, i + 10, false)
        } else {
            f.logic_x(8, false)
        };
        let equal = f.same_value(actual.clone(), expected);
        let bad = f.not(equal);
        assert_eq!(
            solver
                .check(&Query::new(&[premise, bad], &[]).unwrap())
                .unwrap()
                .status,
            Status::Unsat
        );
    }
}

#[test]
fn ghost_definitions_are_total_ordered_and_pure() {
    let decl = "(* vig_ghost *) logic [3:0] g;";
    let init = r#"(* vig_ghost_init, vig_on="g" *) property I; '0; endproperty"#;
    let next = r#"(* vig_ghost_next, vig_on="g" *) property N; g; endproperty"#;
    let good = format!("{decl} {init} {next}");
    let second = good
        .replace(" g;", " h;")
        .replace("\"g\"", "\"h\"")
        .replace("property I", "property J")
        .replace("property N", "property M");
    // Initial dependency order is declaration order, not equation order. Next
    // equations may read later registers (simultaneous, not procedural writes).
    let pair = format!(
        "{} {}",
        good.replace("N; g;", "N; h;"),
        second.replace("'0", "g")
    );
    load(&pair, "g").unwrap();
    for attr in [
        "vig_rule=\"implication\"",
        "vig_using=\"\"",
        "vig_region=\"Any\"",
        "vig_initial",
        "vig_from=\"Any\"",
        "vig_to=\"Any\"",
        "vig_transitions=\"*\"",
        "vig_precheck=\"control_first\"",
        "vig_precheck_seconds=10",
        "vig_precheck_support",
    ] {
        let model = good.replace("vig_ghost_init,", &format!("vig_ghost_init, {attr},"));
        assert!(load(&model, "g").is_err(), "accepted {attr} on init");
    }
    for invalid in [
        "1'b1 ##1 g",
        "@(posedge helper_design.clk) g",
        "disable iff (g[0]) g",
        "g++",
    ] {
        assert!(
            load(&good.replace("N; g;", &format!("N; {invalid};")), "g").is_err(),
            "accepted {invalid}"
        );
    }
    for (model, expected) in [
        (good.replace(init, ""), "missing vig_ghost_init"),
        (good.replace(next, ""), "missing vig_ghost_next"),
        (
            format!("{good} {}", init.replace("property I", "property J")),
            "duplicate vig_ghost_init",
        ),
        (
            format!("{good} {}", next.replace("property N", "property M")),
            "duplicate vig_ghost_next",
        ),
        (good.replace("'0", "g"), "ghost"),
        (pair.replace("'0", "h"), "ghost"),
        (pair.replace("'0", "1'b0 ? h : 0"), "ghost"),
        (
            format!(
                "{} function automatic bit ignore(input bit [3:0] x); return 0; endfunction",
                good.replace("'0", "ignore(g)")
            ),
            "ghost",
        ),
        (
            good.replace("'0", "$past(g, 1, 1'b1, @(posedge helper_design.clk))"),
            "$past",
        ),
        (
            good.replace("N; g", "N; $past(g, 1, 1'b1, @(posedge helper_design.clk))"),
            "$past",
        ),
        (
            good.replace("'0", "order_bit")
                + r#" (* vig_observe="schedule_before",vig_of="A:B" *) bit order_bit;"#,
            "schedule_before",
        ),
        (
            good.replace("N; g", "N; order_bit")
                + r#" (* vig_observe="schedule_before",vig_of="A:B" *) bit order_bit;"#,
            "schedule_before",
        ),
        (
            format!(
                "{good} function automatic bit f(); logic [3:0] x = g; return x[0]; endfunction"
            ),
            "passed as arguments",
        ),
        (
            format!("{good} function automatic bit f(); g[1]++; return 0; endfunction"),
            "modify storage",
        ),
        (good.replace("\"g\"", "\"q\""), "unknown vig_ghost"),
        (
            good.replace("vig_ghost *)", "vig_ghost, vig_step=\"other\" *)"),
            "vig_step",
        ),
        (good.replace("logic [3:0] g;", "logic g[257];"), "vig_ghost"),
        (
            good.replace("logic [3:0] g;", "logic [4096:0] g;"),
            "vig_ghost",
        ),
    ] {
        let error = load(&model, "8'b0").unwrap_err().to_string();
        assert!(error.contains(expected), "{error}\n{model}");
    }
}
