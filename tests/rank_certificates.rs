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
            allow_hierarchical_const: false,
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
    let base = r#"(* vig_rank,vig_region="A" *) property R; 8'd4; endproperty"#;
    for (binding, body) in [("A", "1'b1"), ("Missing", "1'b1"), ("R", "2'b10")] {
        let act =
            format!(r#"(* vig_activation,vig_on="{binding}" *) property Hit; {body}; endproperty"#);
        assert!(load(&format!("{base} {act}")).is_err());
    }
    let act = r#"(* vig_activation,vig_on="R" *) property Hit; q==0; endproperty"#;
    assert!(load(&format!("{base} {act} {}", act.replace("Hit", "Again"))).is_err());
}

#[test]
fn rank_parts_bind_in_declaration_order_not_name_order() {
    let model = load(
        r#"
        (* vig_rank_part,vig_on="Primary" *) property Z; 3'd5; endproperty
        (* vig_rank,vig_region="A,B" *) property Primary; q; endproperty
        (* vig_rank_part,vig_on="Primary" *) property Alpha; 11'd7; endproperty
    "#,
    )
    .unwrap();
    let [rank] = model.graph.ranks() else {
        panic!("expected one tuple")
    };
    let parts: Vec<_> = rank.components().collect();
    assert_eq!(parts[0], ("Primary", rank.expression));
    assert_eq!(
        parts.iter().map(|(name, _)| *name).collect::<Vec<_>>(),
        ["Primary", "Z", "Alpha"]
    );
    let ids: Vec<_> = parts.iter().map(|(_, id)| *id).collect();
    let sys = TransitionSystem::with_expressions(&model.design.design, &ids).unwrap();
    assert_eq!(
        ids.iter()
            .map(|id| sys.pre_expressions[id].width())
            .collect::<Vec<_>>(),
        [2, 3, 11]
    );
}

#[test]
fn invalid_rank_parts_cannot_bind_or_change_a_rank_domain() {
    let check = |attrs: &str, body: &str| {
        load(&format!(
            r#"
        (* vig_rank,vig_region="A" *) property R; q; endproperty
        (* vig_rank_part{attrs} *) property Part; {body}; endproperty"#
        ))
    };
    for target in ["Missing", "A"] {
        let err = check(&format!(",vig_on=\"{target}\""), "q");
        assert!(
            err.err()
                .unwrap()
                .to_string()
                .contains(&format!("rank part references unknown rank: {target}"))
        );
    }
    assert!(check("", "q").is_err());
    for body in ["int'(q)", "$past(q)", "(q=0)"] {
        assert!(check(",vig_on=\"R\"", body).is_err(), "accepted {body}");
    }
    for attr in [
        "vig_region=\"A\"",
        "vig_initial",
        "vig_from=\"A\"",
        "vig_to=\"A\"",
        "vig_transitions=\"none\"",
        "vig_using=\"R\"",
        "vig_rule=\"implication\"",
        "vig_precheck=\"control_first\"",
        "vig_precheck_seconds=1",
        "vig_precheck_support",
    ] {
        assert!(
            check(&format!(",vig_on=\"R\",{attr}"), "q").is_err(),
            "accepted {attr}"
        );
    }
}

#[test]
fn lexicographic_order_allows_lower_resets_but_requires_every_component_known() {
    use vigil::{symbolic::formula::Formula, verification::rank::RankOrder};
    let mut f = Formula::default();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let hi = f.logic_known(2, 1, false);
    let lo = f.logic_known(8, 7, false);
    assert!(RankOrder::lexicographic(&mut f, &[]).is_err());
    assert!(RankOrder::lexicographic(&mut f, &[(&hi, &hi), (&lo, &hi)]).is_err());
    for (h, l, eq, lt, le) in [
        (0, 255, false, true, true),
        (1, 6, false, true, true),
        (1, 7, true, false, true),
        (1, 8, false, false, false),
    ] {
        let h = f.logic_known(2, h, false);
        let l = f.logic_known(8, l, false);
        let order = RankOrder::lexicographic(&mut f, &[(&hi, &h), (&lo, &l)]).unwrap();
        let expected = [eq, lt, le];
        let terms = [order.equal, order.decreasing, order.nonincreasing];
        let answer = solver
            .check(&Query::new(&[], &terms.map(Into::into)).unwrap())
            .unwrap();
        assert_eq!(answer.model, expected.map(vigil::solver::ModelValue::Bool));
    }
    let drop = f.logic_known(2, 0, false);
    let unknown = f.logic_x(8, false);
    for pair in [(&lo, &unknown), (&unknown, &lo)] {
        let order = RankOrder::lexicographic(&mut f, &[(&hi, &drop), pair]).unwrap();
        let strict = f.boolean(true);
        let weak = f.boolean(false);
        for holds in [
            order.holds(&mut f, strict),
            order.holds(&mut f, weak),
            order.nonincreasing_holds(&mut f),
        ] {
            assert_eq!(
                solver
                    .check(&Query::new(&[holds], &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Unsat
            );
        }
    }
}

#[test]
fn three_component_lexicographic_matches_unsigned_concatenation_and_rejects_any_xz() {
    use vigil::{symbolic::formula::Formula, verification::rank::RankOrder};
    let mut f = Formula::default();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let pre = [
        f.logic_input("a0", 2, false, true),
        f.logic_input("a1", 3, false, true),
        f.logic_input("a2", 4, false, true),
    ];
    let post = [
        f.logic_input("b0", 2, false, true),
        f.logic_input("b1", 3, false, true),
        f.logic_input("b2", 4, false, true),
    ];
    let order = RankOrder::lexicographic(
        &mut f,
        &[
            (&pre[0], &post[0]),
            (&pre[1], &post[1]),
            (&pre[2], &post[2]),
        ],
    )
    .unwrap();
    let hi_pre = f.logic_concat(pre[0].clone(), pre[1].clone());
    let cat_pre = f.logic_concat(hi_pre, pre[2].clone());
    let hi_post = f.logic_concat(post[0].clone(), post[1].clone());
    let cat_post = f.logic_concat(hi_post, post[2].clone());
    let expected = RankOrder::new(&mut f, &cat_pre, &cat_post).unwrap();
    for (lhs, rhs) in [
        (order.known_before, expected.known_before),
        (order.known_after, expected.known_after),
        (order.equal, expected.equal),
        (order.decreasing, expected.decreasing),
        (order.nonincreasing, expected.nonincreasing),
    ] {
        let same = f.eq(lhs, rhs);
        let diff = f.not(same);
        assert_eq!(
            solver
                .check(&Query::new(&[diff], &[]).unwrap())
                .unwrap()
                .status,
            Status::Unsat
        );
    }
    // Any X/Z bit in any position or frame must make holds/nonincreasing_holds UNSAT,
    // even when a higher component strictly decreases.
    let drop_pre = [
        f.logic_known(2, 3, false),
        f.logic_known(3, 5, false),
        f.logic_known(4, 9, false),
    ];
    let drop_post = [
        f.logic_known(2, 0, false),
        f.logic_known(3, 7, false),
        f.logic_known(4, 15, false),
    ];
    for pos in 0..3 {
        let w = drop_pre[pos].width();
        let unk = f.logic_x(w, false);
        for pre_side in [true, false] {
            let mut a = drop_pre.clone();
            let mut b = drop_post.clone();
            if pre_side {
                a[pos] = unk.clone();
            } else {
                b[pos] = unk.clone();
            }
            let ord =
                RankOrder::lexicographic(&mut f, &[(&a[0], &b[0]), (&a[1], &b[1]), (&a[2], &b[2])])
                    .unwrap();
            let strict = f.boolean(true);
            let weak = f.boolean(false);
            for holds in [
                ord.holds(&mut f, strict),
                ord.holds(&mut f, weak),
                ord.nonincreasing_holds(&mut f),
            ] {
                assert_eq!(
                    solver
                        .check(&Query::new(&[holds], &[]).unwrap())
                        .unwrap()
                        .status,
                    Status::Unsat
                );
            }
        }
    }
}
