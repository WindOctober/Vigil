use vigil::ffi::CompileRequest;
use vigil::frontend::{FrontendError, LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::TransitionSystem;

fn load(members: &str) -> Result<LoweredModel, FrontendError> {
    lower_with_model(
        &CompileRequest {
            source_files: vec![format!(
                "{}/tests/fixtures/model_functions.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            include_dirs: vec![],
            defines: vec![],
            top_modules: vec!["helper_design".into()],
            parameters: vec![],
        },
        &format!(
            r#"module Model;
                (* vig_node, vig_initial *) property A; 1'b1; endproperty
                (* vig_node *) property B; q == 0; endproperty
                {members}
            endmodule"#
        ),
        "rank-certificates.sva",
    )
}

#[test]
fn rank_operands_preserve_numeric_width_four_state_values_and_helper_calls() {
    let loaded = load(
        r#"
        function automatic logic [128:0] distance(input logic [1:0] state);
            return 129'(state) + 129'd200;
        endfunction
        (* vig_rank, vig_region=" B, A " *) property Wide; distance(q); endproperty
        (* vig_rank, vig_region="A" *) property Unknown; 8'hxz; endproperty
        (* vig_rank, vig_region="A" *) property Zero; 1'b0; endproperty
    "#,
    )
    .unwrap();
    let ranks = loaded.graph.ranks();
    assert_eq!(
        ranks[0].region,
        [
            loaded.graph.find_node("A").unwrap(),
            loaded.graph.find_node("B").unwrap()
        ]
    );
    let expressions: Vec<_> = ranks.iter().map(|rank| rank.expression).collect();
    let mut system =
        TransitionSystem::with_expressions(&loaded.design.design, &expressions).unwrap();
    let q = system
        .updates
        .iter()
        .find(|update| loaded.design.design.signal(update.signal).name == "q")
        .unwrap()
        .before
        .clone();
    let rank = system.pre_expressions[&expressions[0]].clone();
    assert_eq!(rank.width(), 129);
    let three = system.formula.logic_known(2, 3, false);
    let premise = system.formula.same_value(q, three);
    let expected = system.formula.logic_known(129, 203, false);
    let matches = system.formula.same_value(rank, expected);
    let bad = system.formula.not(matches);
    let unknown = system.pre_expressions[&expressions[1]].clone();
    assert_eq!(unknown.width(), 8);
    let payload = system.formula.bits(8, 0x0f);
    let special = system.formula.bits(8, 0xff);
    let correct_payload = system.formula.eq(unknown.payload(), payload);
    let correct_special = system.formula.eq(unknown.special(), special);
    let correct_unknown = system.formula.and(correct_payload, correct_special);
    let bad_unknown = system.formula.not(correct_unknown);
    let zero = system.pre_expressions[&expressions[2]].clone();
    let expected_zero = system.formula.logic_known(1, 0, false);
    let correct_zero = system.formula.same_value(zero, expected_zero);
    let bad_zero = system.formula.not(correct_zero);
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        assert_eq!(
            solver
                .check(&Query::new(std::slice::from_ref(&premise), &[]).unwrap())
                .unwrap()
                .status,
            Status::Sat
        );
        for violation in [&bad, &bad_unknown, &bad_zero] {
            assert_eq!(
                solver
                    .check(&Query::new(&[premise.clone(), violation.clone()], &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Unsat
            );
        }
    }
}

#[test]
fn rank_loading_rejects_invalid_expressions_regions_and_role_attributes() {
    for expression in [
        "int'(q)",
        "$past(q)",
        "q++",
        "(q = 0)",
        "q ##1 q",
        "@(posedge clk) q",
        "disable iff (data) q",
    ] {
        assert!(
            load(&format!(
                r#"(* vig_rank, vig_region="A" *) property Rank; {expression}; endproperty"#
            ))
            .is_err(),
            "accepted {expression}"
        );
    }
    for region in ["", "Missing", "A,A", "A,", " "] {
        assert!(
            load(&format!(
                r#"(* vig_rank, vig_region="{region}" *) property Rank; 8'd4; endproperty"#
            ))
            .is_err()
        );
    }
    for attrs in [
        "vig_rank",
        "vig_rank, vig_region=1",
        "vig_rank, vig_region=\"A\", vig_initial",
        "vig_rank, vig_region=\"A\", vig_transitions=\"none\"",
        "vig_rank, vig_region=\"A\", vig_from=\"A\"",
        "vig_rank, vig_region=\"A\", vig_node",
        "vig_node, vig_region=\"A\"",
    ] {
        assert!(
            load(&format!("(* {attrs} *) property Rank; 1'b1; endproperty")).is_err(),
            "accepted {attrs}"
        );
    }
    assert!(load("(* vig_node *) property WideNode; 8'd3; endproperty").is_err());
}
