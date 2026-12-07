use vigil::ffi::CompileRequest;
use vigil::frontend::LoweredModel;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
use vigil::verification::{CoverageReport, Verdict, verify_coverage};

#[test]
fn attached_invariants_match_native_logical_and_types_and_four_state_values() {
    for (node, invariant, unknown) in [
        ("bit'(1)", "1'bx", true),
        ("bit'(1)", "1'bz", true),
        ("bit'(0)", "1'bx", false),
        ("bit'(1)", "bit'(0)", false),
    ] {
        let attached = load(
            &proof(&format!(
                "(* vig_invariant, vig_on=\"Any\" *) property Relation; {invariant}; endproperty"
            ))
            .replace("property Any; 1'b1;", &format!("property Any; {node};")),
        )
        .unwrap();
        let native = load(&proof("").replace(
            "property Any; 1'b1;",
            &format!("property Any; ({node}) && ({invariant});"),
        ))
        .unwrap();
        let attached_id = attached.graph.nodes()[0].predicate;
        let native_id = native.graph.nodes()[0].predicate;
        assert_eq!(
            attached.design.design.expression(attached_id).ty,
            native.design.design.expression(native_id).ty,
            "{node} && {invariant}"
        );
        let attached_system = TransitionSystem::with_expressions(
            &attached.design.design,
            &attached.graph.state_expressions(),
        )
        .unwrap();
        let native_system = TransitionSystem::with_expressions(
            &native.design.design,
            &native.graph.state_expressions(),
        )
        .unwrap();
        let mut formula = vigil::symbolic::formula::Formula::default();
        let expected = if unknown {
            formula.logic_x(1, false)
        } else {
            formula.logic_known(1, 0, false)
        };
        for (actual, reference) in [
            (
                &attached_system.pre_expressions,
                &native_system.pre_expressions,
            ),
            (
                &attached_system.post_expressions,
                &native_system.post_expressions,
            ),
        ] {
            let agrees =
                formula.same_value(actual[&attached_id].clone(), reference[&native_id].clone());
            let correct = formula.same_value(actual[&attached_id].clone(), expected.clone());
            let both = formula.and(agrees, correct);
            let mismatch = formula.not(both);
            for backend in Backend::ALL {
                let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
                config.backends = vec![backend];
                let answer = Portfolio::new(config)
                    .unwrap()
                    .check(&Query::new(std::slice::from_ref(&mismatch), &[]).unwrap())
                    .unwrap();
                assert_eq!(
                    answer.status,
                    Status::Unsat,
                    "{backend:?}: {node} && {invariant}"
                );
            }
        }
    }
}

const RTL: &str = r#"module dut(input bit clk);
    bit [3:0] q = 3;
    always @(posedge clk) if (q != 0) q <= q - 1'b1;
    Goal: assert property (@(posedge clk) s_eventually (q == 0));
endmodule"#;

fn proof(extra: &str) -> String {
    format!(
        r#"(* vig_target="Goal" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *)
        property Step; 1'b1; endproperty
        {extra}
    endmodule"#
    )
}

fn load(source: &str) -> Result<LoweredModel, String> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("dut.sv");
    std::fs::write(&path, RTL).unwrap();
    let request = CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["dut".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        allow_hierarchical_const: false,
    };
    vigil::frontend::lower_with_model(&request, source, "proof.sva")
        .map_err(|error| error.to_string())
}

fn coverage(model: &LoweredModel, backend: Backend) -> Result<CoverageReport, String> {
    let design = &model.design.design;
    let mut system = TransitionSystem::with_expressions(design, &model.graph.state_expressions())
        .map_err(|error| error.to_string())?;
    let initial = system
        .initial_state(design, &InitialOptions::default())
        .map_err(|error| error.to_string())?;
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    config.backends = vec![backend];
    verify_coverage(
        design,
        &model.graph,
        &mut system,
        initial.predicate,
        &Portfolio::new(config).unwrap(),
    )
    .map_err(|error| error.to_string())
}

#[test]
fn attached_invariants_require_initial_coverage_and_inductive_preservation() {
    for backend in Backend::ALL {
        for (predicate, expected) in [
            ("q <= 3", Verdict::Proven),
            ("q == 0", Verdict::CoverageFailed),
            ("q == 3", Verdict::CoverageFailed),
            ("1'b0", Verdict::CoverageFailed),
        ] {
            let model = load(&proof(&format!(
                "(* vig_invariant, vig_on=\"Any\" *) property Relation; {predicate}; endproperty"
            )))
            .unwrap();
            let report = coverage(&model, backend).unwrap();
            assert_eq!(
                report.verdict, expected,
                "{backend:?}: {predicate}: {report:?}"
            );
            assert!(
                report
                    .checks
                    .iter()
                    .all(|check| check.answer.status.is_definite())
            );
            if expected == Verdict::CoverageFailed {
                assert!(
                    report
                        .checks
                        .iter()
                        .any(|check| check.answer.status == Status::Sat)
                );
            }
        }
    }
}

#[test]
fn observation_declarations_do_not_add_hardware_and_unbound_aliases_cannot_prove() {
    let baseline = load(&proof("")).unwrap();
    for predicate in ["1'b1", "previous == q", "previous === 4'h0"] {
        let model = load(&proof(&format!(
            r#"
            (* vig_observe="rank.previous", vig_of="Distance" *)
            logic [3:0] previous;
            function automatic bit equal(input logic [3:0] a, b);
                return a === b;
            endfunction
            (* vig_invariant, vig_on="Any" *)
            property Relation; ({predicate}) && equal(previous, previous); endproperty
        "#
        )))
        .unwrap();
        assert_eq!(
            model.design.design.signals(),
            baseline.design.design.signals()
        );
        assert_eq!(
            model.design.design.processes(),
            baseline.design.design.processes()
        );
        assert_eq!(
            model.design.design.continuous_assignments(),
            baseline.design.design.continuous_assignments()
        );
        let error = coverage(&model, Backend::Z3).unwrap_err();
        assert!(error.contains("proof observations require"), "{error}");
    }
}

#[test]
fn proof_declarations_reject_writes_shadowing_and_invalid_node_bindings() {
    for extra in [
        "logic [3:0] previous;",
        "(* vig_observe=\"rank.previous\", vig_of=\"Distance\" *) logic [3:0] previous = 0;",
        "(* vig_observe=\"rank.previous\", vig_of=\"Distance\" *) logic signed [3:0] previous;",
        "(* vig_observe=\"rank.previous\", vig_of=\"Distance\" *) logic [3:0] q;",
        "(* vig_observe=\"rank.previous\", vig_of=\"Distance\" *) logic previous[4];",
        "(* vig_observe=\"rank.previous\", vig_of=\"Distance\" *) logic [3:0] previous; (* vig_invariant, vig_on=\"Any\" *) property Bad; 1'b1 || ((previous = 0) == 0); endproperty",
        "(* vig_observe=\"rank.previous\", vig_of=\"Distance\" *) logic [3:0] previous; function automatic bit hidden(); return previous == 0; endfunction",
        "(* vig_invariant, vig_on=\"Missing\" *) property Bad; 1'b1; endproperty",
        "(* vig_invariant, vig_on=\"Any\" *) property Bad; 1'b1; endproperty (* vig_invariant, vig_on=\"Any\" *) property Bad; 1'b1; endproperty",
    ] {
        assert!(load(&proof(extra)).is_err(), "{extra}");
    }
}

#[test]
fn unimplemented_certificate_extensions_are_rejected_not_ignored() {
    for attribute in ["vig_subtask", "vig_witness"] {
        let source =
            proof("").replace("module Proof;", &format!("(* {attribute} *) module Proof;"));
        let error = load(&source).unwrap_err();
        assert!(error.contains("unsupported model attribute"), "{error}");
    }
    for attribute in [
        "vig_event",
        "vig_activate",
        "vig_fairness",
        "vig_obligation",
        "vig_phase",
        "vig_compare",
        "vig_recurrent",
        "vig_input",
        "vig_signal",
    ] {
        let source = proof(&format!(
            "(* {attribute} *) property Extra; 1'b1; endproperty"
        ));
        let error = load(&source).unwrap_err();
        assert!(error.contains("unsupported model attribute"), "{error}");
    }
}

#[test]
fn standalone_coverage_binds_global_ghosts_in_declaration_order() {
    // Init may read an earlier register; next values are simultaneous. The
    // two registers swap, so exactly one (but not a fixed one) is always set.
    let graph = proof(
        r#"
        (* vig_ghost,vig_step="global" *) bit a;
        (* vig_ghost,vig_step="global" *) bit b;
        (* vig_ghost_init,vig_on="b" *) property IB; !a; endproperty
        (* vig_ghost_init,vig_on="a" *) property IA; 1'b0; endproperty
        (* vig_ghost_next,vig_on="a" *) property NA; b; endproperty
        (* vig_ghost_next,vig_on="b" *) property NB; a; endproperty
        (* vig_invariant,vig_on="Any" *) property Swap; a ^ b; endproperty"#,
    );
    for backend in Backend::ALL {
        let check = |m: &str| coverage(&load(m).unwrap(), backend);
        assert_eq!(check(&graph).unwrap().verdict, Verdict::Proven);
        assert_eq!(
            check(&graph.replace("NB; a", "NB; b")).unwrap().verdict,
            Verdict::CoverageFailed
        );
        assert!(
            check(&graph.replace(",vig_step=\"global\"", ""))
                .unwrap_err()
                .contains("sample-clocked ghost variables require liveness verification")
        );
    }
}
