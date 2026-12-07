//! Preserve the sampled RAM-release premise and the tiled coloring expression.
use vigil::case::Case;
use vigil::ffi::CompileRequest;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{TransitionOptions, TransitionSystem};

#[test]
fn bedrock_ram_reads_back_a_write_at_any_symbolic_address_after_the_edge() {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/bedrock-rtl/upstream"
    );
    let request = CompileRequest {
        source_files: [
            "pkg/br_math_pkg.sv",
            "misc/rtl/br_misc_unused.sv",
            "ram/rtl/br_ram_flops_tile.sv",
        ]
        .map(|p| format!("{root}/{p}"))
        .into(),
        include_dirs: vec![format!("{root}/macros")],
        top_modules: vec!["br_ram_flops_tile".into()],
        parameters: vec!["Depth=4".into(), "Width=8".into()],
        defines: vec![],
        allow_hierarchical_const: false,
    };
    let mut d = vigil::frontend::lower(&request).unwrap().design;
    let rd = d.signals().iter().find(|s| s.name == "rd_data").unwrap();
    let read = d.add_expr(vigil::vir::Expr::new(
        vigil::vir::ExprKind::Signal(rd.id),
        rd.ty.clone(),
    ));
    let mut s = TransitionSystem::with_expressions(&d, &[read]).unwrap();
    let input = |name: &str| {
        s.inputs
            .iter()
            .find(|i| d.signal(i.signal).name == name)
            .unwrap()
    };
    let mut premises = vec![s.relation.clone()];
    for (v, b) in [
        (input("wr_clk").before.clone(), false),
        (input("wr_clk").sampled.clone(), true),
        (input("wr_valid").sampled.clone(), true),
    ] {
        let level = s.formula.logic_known(1, u64::from(b), false);
        premises.push(s.formula.same_value(v, level));
    }
    premises.push(s.formula.same_value(
        input("rd_addr").sampled.clone(),
        input("wr_addr").sampled.clone(),
    ));
    let equal = s.formula.same_value(
        s.post_expressions[&read].clone(),
        input("wr_data").sampled.clone(),
    );
    let mut wrong = premises.clone();
    wrong.push(s.formula.not(equal));
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (q, status) in [(&premises, Status::Sat), (&wrong, Status::Unsat)] {
            assert_eq!(
                solver.check(&Query::new(q, &[]).unwrap()).unwrap().status,
                status,
                "{backend:?}"
            );
        }
    }
}

#[test]
fn all_seven_imported_flop_fifo_configurations_build_transitions_with_ram_contracts() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for number in [288, 289, 304, 305, 306, 307, 308] {
        let case = Case::read(&root.join(format!(
            "benchmark/Liveness/cases/LIV-{number:06}/vigil.toml"
        )))
        .unwrap();
        let design = vigil::frontend::lower(&case.request).unwrap().design;
        TransitionSystem::with_options(&design, &[], case.transition_options())
            .unwrap_or_else(|err| panic!("LIV-{number:06}: {err}"));
    }
}

#[test]
fn coloring_selects_the_original_memory_column_without_assuming_the_invariant() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    // Distinct columns exercise both width tiles and both depth tiles.
    let contents = [
        0b100001_u64,
        0b010010,
        0b001100,
        0b111000,
        0b000111,
        0b100101,
    ];
    let packed = contents
        .iter()
        .enumerate()
        .fold(0, |v, (i, word)| v | (word << (6 * i)));
    let request = CompileRequest {
        source_files: vec![
            root.join("tests/fixtures/ram_invariant_adapter.sv")
                .display()
                .to_string(),
            root.join("benchmark/Liveness/bedrock-rtl/normalized/br_fifo_flops.sv")
                .display()
                .to_string(),
        ],
        top_modules: vec!["br_fifo_flops".into()],
        parameters: vec![format!("Contents=36'h{packed:x}")],
        include_dirs: vec![],
        defines: vec![],
        allow_hierarchical_const: false,
    };
    let mut expected_column = "6'b0".to_owned();
    for bit in 0..6 {
        let column = contents
            .iter()
            .enumerate()
            .fold(0, |v, (row, word)| v | (((word >> bit) & 1) << row));
        expected_column = format!("index == {bit} ? 6'd{column} : ({expected_column})");
    }
    let model = format!(
        r#"module Proof;
        (* vig_node, vig_initial *) property Column;
            u_vigil_tcl_environment.magic_column == ({expected_column});
        endproperty
    endmodule"#
    );
    let loaded = vigil::frontend::lower_with_model(&request, &model, "column.sva").unwrap();
    let design = &loaded.design.design;
    let expressions = loaded.graph.state_expressions();
    let mut s =
        TransitionSystem::with_options(design, &expressions, TransitionOptions::default()).unwrap();
    let correct = s
        .formula
        .is_true(s.pre_expressions[&loaded.graph.nodes()[0].predicate].clone());
    let wrong_column = s.formula.not(correct);
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        assert_eq!(
            Portfolio::new(config)
                .unwrap()
                .check(&Query::new(std::slice::from_ref(&wrong_column), &[]).unwrap())
                .unwrap()
                .status,
            Status::Unsat
        );
    }
    assert!(
        design
            .properties()
            .iter()
            .any(|p| p.name == "fv_invariant_at_most_two_ones"
                && p.kind == vigil::vir::PropertyKind::Assert)
    );
    assert!(
        loaded
            .graph
            .contract()
            .sampled
            .iter()
            .all(|a| !a.condition.name.contains("fv_invariant_at_most_two_ones"))
    );

    // Nonzero RAM is forbidden on a sampled reset release, not forever.
    // Column zero has three ones: SAT also checks that the auxiliary assertion
    // has not silently become an environment assumption.
    let premise =
        vigil::environment::step_constraints(design, loaded.graph.contract(), &mut s).unwrap();
    for (previous_reset, new_clock, expected) in [
        (1, 1, Status::Unsat),
        (0, 1, Status::Sat),
        (1, 0, Status::Sat),
    ] {
        let mut assertions = vec![premise.clone(), s.relation.clone()];
        for input in &s.inputs {
            let name = design.signal(input.signal).name.as_str();
            for (after, value) in [(false, input.before.clone()), (true, input.sampled.clone())] {
                let bits = if name == "clk" && after { new_clock } else { 0 };
                let expected = s.formula.logic_known(value.width(), bits, value.signed());
                assertions.push(s.formula.same_value(value, expected));
            }
        }
        for history in &s.histories {
            let expected = s.formula.logic_known(1, previous_reset, false);
            assertions.push(s.formula.same_value(history.before.clone(), expected));
        }
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            assert_eq!(
                Portfolio::new(config)
                    .unwrap()
                    .check(&Query::new(&assertions, &[]).unwrap())
                    .unwrap()
                    .status,
                expected
            );
        }
    }
}
