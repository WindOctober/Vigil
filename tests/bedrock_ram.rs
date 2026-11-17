//! Preserve the sampled RAM-release premise and the tiled coloring expression.
use vigil::case::Case;
use vigil::ffi::{self, CompileRequest};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{TransitionOptions, TransitionSystem};

#[test]
fn all_seven_imported_flop_fifo_configurations_compile_with_ram_contracts() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for number in [288, 289, 304, 305, 306, 307, 308] {
        let case = Case::read(&root.join(format!(
            "benchmark/Liveness/cases/LIV-{number:06}/case.json"
        )))
        .unwrap();
        let result = ffi::compile(&case.request).unwrap();
        assert!(result.ok, "LIV-{number:06}: {:?}", result.diagnostics);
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
