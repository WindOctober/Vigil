use vigil::ffi::CompileRequest;
use vigil::frontend::LoweredModel;
use vigil::initialization::InitialState;
use vigil::solver::{Backend, Config, Portfolio, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::transition::{TransitionId, TransitionSystem};
use vigil::verification::{Frame, Obligation, Report, Verdict};
mod common;
fn verify(
    design: &vigil::vir::Design,
    graph: &vigil::abstraction::Graph,
    initial: InitialState,
    solver: &Portfolio,
) -> vigil::solver::Result<Report> {
    vigil::verification::verify(
        design,
        graph,
        initial,
        &common::fixture_clocks(design),
        Default::default(),
        solver,
    )
}

fn solver() -> Portfolio {
    Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap()
}

fn load(members: &str) -> LoweredModel {
    load_environment(members, "")
}

fn load_environment(members: &str, environment: &str) -> LoweredModel {
    common::lower(
        &CompileRequest {
            source_files: vec![format!(
                "{}/tests/fixtures/abstraction_coverage.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            top_modules: vec!["coverage_toggle".into()],
            allow_hierarchical_const: false,
            include_dirs: vec![],
            defines: vec![],
            parameters: vec![],
        },
        &format!("module Model; {members} endmodule"),
        "coverage.sva",
        Some(&common::rtl(environment)),
    )
    .unwrap()
}

fn run(members: &str, initial: InitialState) -> Report {
    let loaded = load(members);
    verify(&loaded.design.design, &loaded.graph, initial, &solver()).unwrap()
}

fn run_environment(members: &str, initial: InitialState, environment: &str) -> Report {
    let loaded = load_environment(members, environment);
    verify(&loaded.design.design, &loaded.graph, initial, &solver()).unwrap()
}

const TOGGLE: &str = r#"
    (* vig_node, vig_initial *) property Zero; q == 0; endproperty
    (* vig_node *) property One; q == 1; endproperty
    (* vig_edge, vig_from="Zero", vig_to="Zero" *) property ZZ; 1'b1; endproperty
    (* vig_edge, vig_from="Zero", vig_to="One" *) property ZO; 1'b1; endproperty
    (* vig_edge, vig_from="One", vig_to="Zero" *) property OZ; 1'b1; endproperty
    (* vig_edge, vig_from="One", vig_to="One" *) property OO; 1'b1; endproperty
"#;

#[test]
fn concrete_transition_references_are_checked_and_cannot_remove_a_step() {
    let explicit = TOGGLE.replace("(* vig_edge,", "(* vig_edge, vig_transitions=\"T0\",");
    let report = run(&explicit, InitialState::Declarations);
    assert_eq!(report.verdict, Verdict::Proven);
    assert!(
        report
            .checks
            .iter()
            .filter(|c| matches!(c.obligation, Obligation::SuccessorCoverage(_)))
            .all(|c| c.transition == Some(TransitionId(0)))
    );
    let missing = explicit.replace(
        "vig_transitions=\"T0\", vig_from=\"Zero\", vig_to=\"One\"",
        "vig_transitions=\"none\", vig_from=\"Zero\", vig_to=\"One\"",
    );
    let report = run(&missing, InitialState::Declarations);
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    let failure = report
        .checks
        .iter()
        .find(|c| c.name == "Zero successor coverage")
        .unwrap();
    assert_eq!(failure.transition, Some(TransitionId(0)));
    assert!(
        failure
            .witness
            .iter()
            .any(|v| v.name == "q" && v.frame == Frame::After && v.bits == "1")
    );

    let unknown = load(&explicit.replace("\"T0\"", "\"T999\""));
    let error = verify(
        &unknown.design.design,
        &unknown.graph,
        InitialState::Declarations,
        &solver(),
    )
    .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("unknown concrete transition T999")
    );
}

#[test]
fn declarations_initial_contract_and_initial_node_labels_remain_distinct() {
    let report = run(TOGGLE, InitialState::Declarations);
    assert_eq!(report.verdict, Verdict::Proven, "{report:?}");
    let report = run(TOGGLE, InitialState::Symbolic);
    // The unspecified-storage policy cannot discard the explicit q = 0 initializer.
    assert_eq!(report.verdict, Verdict::Proven);

    let restricted = TOGGLE;
    let environment = "initial Start: assume (q == 0);";
    assert_eq!(
        run_environment(restricted, InitialState::Symbolic, environment).verdict,
        Verdict::Proven
    );
    // Initial assumptions must not be used to remove later source nodes / steps.
    let missing_return = restricted.replace("property OZ; 1'b1;", "property OZ; 1'b0;");
    let report = run_environment(&missing_return, InitialState::Symbolic, environment);
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    assert!(
        report
            .checks
            .iter()
            .any(|c| c.name == "One successor coverage" && c.answer.status == Status::Sat)
    );
}

#[test]
fn missing_self_loops_and_disabled_edges_cannot_discard_concrete_steps() {
    for broken in [
        TOGGLE.replace("property ZZ; 1'b1;", "property ZZ; 1'b0;"),
        TOGGLE.replace("property ZO; 1'b1;", "property ZO; 1'bx;"),
    ] {
        let report = run(&broken, InitialState::Declarations);
        assert_eq!(report.verdict, Verdict::CoverageFailed);
        let failure = report
            .checks
            .iter()
            .find(|c| c.name == "Zero successor coverage")
            .unwrap();
        assert_eq!(failure.answer.status, Status::Sat);
        assert!(
            failure
                .witness
                .iter()
                .any(|v| v.name == "q" && v.frame == Frame::Before && v.bits == "0")
        );
        assert!(failure.witness.iter().any(|v| v.frame == Frame::After));
    }
}

#[test]
fn input_predicates_and_guards_use_composable_settled_boundaries() {
    let model = r#"
        (* vig_node, vig_initial *) property Low; !gate; endproperty
        (* vig_node, vig_initial *) property High; gate; endproperty
        (* vig_edge, vig_from="Low", vig_to="Low" *) property LL; !gate; endproperty
        (* vig_edge, vig_from="High", vig_to="High" *) property HH; gate; endproperty
    "#;
    let report = run(model, InitialState::Declarations);
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    let failure = report
        .checks
        .iter()
        .find(|c| c.name == "Low successor coverage")
        .unwrap();
    assert_eq!(failure.answer.status, Status::Sat);
    for (frame, bits) in [(Frame::Before, "0"), (Frame::After, "1")] {
        assert!(
            failure
                .witness
                .iter()
                .any(|v| v.name == "enable" && v.frame == frame && v.bits == bits)
        );
    }
    let complete = format!(
        r#"{model}
        (* vig_edge, vig_from="Low", vig_to="High" *) property LH; !gate; endproperty
        (* vig_edge, vig_from="High", vig_to="Low" *) property HL; gate; endproperty
    "#
    );
    assert_eq!(
        run(&complete, InitialState::Declarations).verdict,
        Verdict::Proven
    );
}

#[test]
fn inconsistent_initial_sets_never_produce_a_success_verdict() {
    assert_eq!(
        run_environment(
            TOGGLE,
            InitialState::Symbolic,
            "always_comb Never: assume (1'b0);"
        )
        .verdict,
        Verdict::InconsistentInitial
    );
    assert_eq!(
        run_environment(
            TOGGLE,
            InitialState::Declarations,
            "initial Opposite: assume (q == 1);"
        )
        .verdict,
        Verdict::InconsistentInitial
    );
}

#[test]
fn overlapping_predicates_and_redundant_edges_are_valid_overapproximations() {
    let model = r#"
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_node *) property Zero; q == 0; endproperty
        (* vig_node *) property Empty; 1'b0; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property AA; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Zero" *) property AZ; 1'b1; endproperty
        (* vig_edge, vig_from="Zero", vig_to="Any" *) property ZA; 1'b1; endproperty
    "#;
    let report = run(model, InitialState::Symbolic);
    assert_eq!(report.verdict, Verdict::Proven);
    assert!(
        report
            .checks
            .iter()
            .any(|c| c.name == "Empty step domain" && c.answer.status == Status::Unsat)
    );
}

fn lfsr(model: &str) -> LoweredModel {
    let root = env!("CARGO_MANIFEST_DIR");
    common::lower(
        &CompileRequest {
            source_files: vec![format!(
                "{root}/benchmark/Liveness/opentitan-fpv/local/prim_lfsr.sv"
            )],
            top_modules: vec!["prim_lfsr".into()],
            allow_hierarchical_const: false,
            include_dirs: vec![format!(
                "{root}/benchmark/Liveness/opentitan-fpv/upstream/hw/ip/prim/rtl"
            )],
            defines: vec!["FORMAL_LFSR_RETURN".into()],
            parameters: vec!["LfsrDw=8".into()],
        },
        model,
        "lfsr.sva",
        None,
    )
    .unwrap()
}

#[test]
fn real_lfsr_graph_is_a_conditional_overapproximation_on_every_backend() {
    let loaded = lfsr(common::lfsr_model());
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let report = verify(
            &loaded.design.design,
            &loaded.graph,
            common::lfsr_initial(&loaded.design.design),
            &Portfolio::new(config).unwrap(),
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::Proven, "{backend:?}: {report:?}");
        assert!(
            report
                .checks
                .iter()
                .filter(|c| matches!(c.obligation, Obligation::NodeStepFeasibility(_)))
                .all(|c| c.answer.status == Status::Sat)
        );
    }
}

#[test]
fn lfsr_unknown_initial_states_and_missing_return_edges_have_witnesses() {
    let source = common::lfsr_model();
    let loaded = lfsr(source);
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    let failure = report
        .checks
        .iter()
        .find(|c| c.obligation == Obligation::InitialCoverage)
        .unwrap();
    assert!(
        failure
            .witness
            .iter()
            .any(|v| v.name == "lfsr_q" && (v.bits.contains('x') || v.bits.contains('z')))
    );

    let missing_return = source.replace(
        "property ReturnSeed;\n        1'b1;",
        "property ReturnSeed;\n        1'b0;",
    );
    let loaded = lfsr(&missing_return);
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        common::lfsr_initial(&loaded.design.design),
        &solver(),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    let failure = report
        .checks
        .iter()
        .find(|c| c.name == "Orbit successor coverage")
        .unwrap();
    assert_eq!(failure.answer.status, Status::Sat);
    assert!(
        failure
            .witness
            .iter()
            .any(|v| v.name == "lfsr_q" && v.frame == Frame::After && v.bits == "00000001")
    );
}

#[test]
fn solver_failures_leave_the_certificate_inconclusive() {
    let loaded = load(TOGGLE);
    let config = Config::new("/nonexistent/vigil-worker");
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &Portfolio::new(config).unwrap(),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::Inconclusive);
}

// The raw API intentionally accepts a caller-supplied initial relation. Keep
// this boundary regression separate from source-driven initialization.
fn raw_coverage(
    loaded: &LoweredModel,
    initial: impl FnOnce(&mut TransitionSystem) -> BoolTerm,
) -> vigil::verification::CoverageReport {
    let mut system = TransitionSystem::with_expressions(
        &loaded.design.design,
        &loaded.graph.state_expressions(),
    )
    .unwrap();
    let initial = initial(&mut system);
    vigil::verification::verify_coverage(
        &loaded.design.design,
        &loaded.graph,
        &mut system,
        initial,
        &solver(),
    )
    .unwrap()
}

#[test]
fn supplied_initial_relations_are_not_restricted_by_initial_node_labels() {
    let loaded = load(TOGGLE);
    assert_eq!(
        raw_coverage(&loaded, |s| s.declaration_initial.clone()).verdict,
        Verdict::Proven
    );
    let report = raw_coverage(&loaded, |s| {
        let q = s
            .updates
            .iter()
            .find(|u| loaded.design.design.signal(u.signal).name == "q")
            .unwrap()
            .before
            .clone();
        let one = s.formula.logic_known(1, 1, false);
        s.formula.same_value(q, one)
    });
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    assert!(
        report
            .checks
            .iter()
            .any(|c| c.obligation == Obligation::InitialCoverage && c.answer.status == Status::Sat)
    );
    assert_eq!(
        raw_coverage(&loaded, |s| s.formula.boolean(false)).verdict,
        Verdict::InconsistentInitial
    );
}

#[test]
fn source_assumptions_keep_their_scope_in_both_coverage_entry_points() {
    let graph = r#"
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; !enable; endproperty"#;
    for (source, expected) in [
        ("", Verdict::CoverageFailed),
        ("always_comb Disabled: assume (!enable);", Verdict::Proven),
        (
            "Disabled: assume property (@(posedge clk) !enable);",
            Verdict::CoverageFailed,
        ),
        (
            "initial Disabled: assume (!enable);",
            Verdict::CoverageFailed,
        ),
        (
            "always_comb Impossible: assume (1'b0);",
            Verdict::InconsistentInitial,
        ),
    ] {
        let loaded = load_environment(graph, source);
        let raw = raw_coverage(&loaded, |s| s.declaration_initial.clone());
        let scheduled = verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Auto,
            &solver(),
        )
        .unwrap();
        assert_eq!(raw.verdict, expected, "raw: {source}");
        assert_eq!(scheduled.verdict, expected, "scheduled: {source}");
    }
}
