use vigil::ffi::CompileRequest;
use vigil::frontend::LoweredModel;
mod common;

fn lower_with_model(
    request: &CompileRequest,
    model: &str,
    path: &str,
) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    common::lower(
        request,
        model,
        path,
        Some(&common::progress_environment("", true)),
    )
}
use vigil::initialization::InitialState;
use vigil::liveness::Verdict;
use vigil::solver::{Backend, Config, Portfolio, Status};
use vigil::verification::Frame;

fn verify(
    design: &vigil::vir::Design,
    graph: &vigil::abstraction::Graph,
    initial: InitialState,
    solver: &Portfolio,
) -> vigil::solver::Result<vigil::liveness::Report> {
    vigil::liveness::verify(
        design,
        graph,
        initial,
        &common::fixture_clocks(design),
        Default::default(),
        solver,
    )
}

fn solver(backend: Option<Backend>) -> Portfolio {
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    if let Some(backend) = backend {
        config.backends = vec![backend];
    }
    Portfolio::new(config).unwrap()
}

#[test]
fn unsupported_temporal_rules_do_not_fall_back_to_recurrence_proofs() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("design.sv");
    for target in [
        "s_eventually always a",
        "a |-> s_eventually b",
        "s_eventually (a ##1 b)",
        "(s_eventually a) or (s_eventually always b)",
    ] {
        std::fs::write(&path, format!(
            "module dut(input bit clk, a, b); Goal: assert property (@(posedge clk) {target}); endmodule"
        )).unwrap();
        let loaded = vigil::frontend::lower_with_model(
            &CompileRequest {
                source_files: vec![path.display().to_string()],
                top_modules: vec!["dut".into()],
                include_dirs: vec![],
                defines: vec![],
                parameters: vec![],
                allow_hierarchical_const: false,
            },
            r#"(* vig_target="Goal" *) module Proof;
                (* vig_node, vig_initial *) property Any; 1'b1; endproperty
                (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
            endmodule"#,
            "proof.sva",
        )
        .unwrap();
        let error = vigil::liveness::verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Auto,
            &["clk".into()],
            Default::default(),
            &solver(Some(Backend::Z3)),
        )
        .unwrap_err();
        assert!(
            error.to_string().contains("unsupported liveness target"),
            "{target}: {error}"
        );
    }
}

fn load_lfsr(model: &str) -> LoweredModel {
    let root = env!("CARGO_MANIFEST_DIR");
    common::lower(
        &CompileRequest {
            allow_hierarchical_const: false,
            source_files: vec![format!(
                "{root}/benchmark/Liveness/opentitan-fpv/local/prim_lfsr.sv"
            )],
            top_modules: vec!["prim_lfsr".into()],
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

fn lfsr_with(extra: &str) -> LoweredModel {
    // Negative tests retain the authoritative contract and graph, replacing only ranks.
    let prefix = common::lfsr_model()
        .split("    (* vig_rank")
        .next()
        .unwrap();
    load_lfsr(&format!("{prefix}{extra}\nendmodule"))
}

fn lfsr() -> LoweredModel {
    lfsr_with("")
}

fn lfsr_ranked() -> LoweredModel {
    load_lfsr(common::lfsr_model())
}

#[test]
fn lfsr_configured_reset_establishes_the_seed_without_a_declaration_initializer() {
    let loaded = lfsr_ranked();
    for backend in Backend::ALL {
        let report = verify(
            &loaded.design.design,
            &loaded.graph,
            common::lfsr_initial(&loaded.design.design),
            &solver(Some(backend)),
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::Proven, "{backend:?}: {report:?}");
        assert_eq!(
            report.coverage.initialization.unwrap().source,
            vigil::symbolic::transition::InitializationSource::AfterReset
        );
        let initial = report
            .coverage
            .checks
            .iter()
            .find(|c| c.obligation == vigil::verification::Obligation::InitialFeasibility)
            .unwrap();
        assert!(
            initial
                .witness
                .iter()
                .any(|v| v.name == "lfsr_q" && v.bits == "00000001")
        );
    }
}

#[test]
fn lfsr_recurrence_certificate_is_checked_on_all_native_backends() {
    // Also retain the stronger, separate arbitrary-known-state experiment.
    let environment = common::rtl("initial Known: assume (!$isunknown(lfsr_q));");
    let case = vigil::case::Case::read(std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/cases/LIV-000422/case.json"
    )))
    .unwrap();
    let loaded = common::lower(
        &case.request,
        common::lfsr_model(),
        "lfsr.sva",
        Some(&environment),
    )
    .unwrap();
    for backend in Backend::ALL {
        let report = verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Symbolic,
            &solver(Some(backend)),
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::Proven, "{backend:?}: {report:?}");
        assert!(
            report
                .checks
                .iter()
                .filter(|c| !c.classification)
                .all(|c| c.answer.status == Status::Unsat)
        );
        assert_eq!(
            report.components,
            [
                vec!["Zero".to_string()],
                vec!["Seed".to_string(), "Orbit".to_string()]
            ]
        );
        assert_eq!(
            report.bad_components,
            [vec!["Zero".to_string()], vec!["Orbit".to_string()]]
        );
    }
}

#[test]
fn abstract_bad_sccs_request_a_certificate_instead_of_reporting_an_rtl_bug() {
    let loaded = lfsr();
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        common::lfsr_initial(&loaded.design.design),
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::NeedsCertificate);
    assert_eq!(report.bad_components.len(), 2);
}

#[test]
fn invalid_descent_returns_a_local_certificate_witness() {
    let loaded =
        lfsr_with(r#"(* vig_rank, vig_region="Orbit" *) property BadRank; 8'd0; endproperty"#);
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        common::lfsr_initial(&loaded.design.design),
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::CertificateRejected);
    let check = report
        .checks
        .iter()
        .find(|c| c.name.contains("rank decreases"))
        .unwrap();
    assert_eq!(check.answer.status, Status::Sat);
    assert!(
        check
            .witness
            .iter()
            .any(|v| v.name == "lfsr_q" && v.frame == Frame::Before && v.bits != "00000001")
    );
}

fn try_fixture(
    top: &str,
    extra: &str,
    progress: bool,
) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    try_fixture_task(top, extra, progress, "")
}

fn try_fixture_task(
    top: &str,
    extra: &str,
    progress: bool,
    environment_members: &str,
) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    let source = format!(
        r#"(* vig_target="Goal_A" *) module Model;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any", vig_transitions="T0" *) property Step; 1'b1; endproperty
        {extra}
    endmodule"#
    );
    common::lower(
        &CompileRequest {
            allow_hierarchical_const: false,
            source_files: vec![format!(
                "{}/tests/fixtures/liveness.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            top_modules: vec![top.into()],
            include_dirs: vec![],
            defines: vec![],
            parameters: vec![],
        },
        &source,
        "progress.sva",
        Some(&common::progress_environment(environment_members, progress)),
    )
}

fn fixture(top: &str, extra: &str, progress: bool) -> LoweredModel {
    try_fixture(top, extra, progress).unwrap()
}

#[test]
fn arithmetic_multisignal_rank_is_not_booleanized_or_limited_to_small_state() {
    let loaded = fixture(
        "expression_progress",
        r#"
        (* vig_rank, vig_region="Any" *) property Distance;
            remaining == 0 ? 64'd0 : 64'(remaining) * 64'd2 + 64'(phase);
        endproperty
    "#,
        true,
    );
    for backend in Backend::ALL {
        let report = verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Declarations,
            &solver(Some(backend)),
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::Proven, "{backend:?}: {report:?}");
    }
}

#[test]
fn unsigned_wraparound_and_unknown_rank_values_are_checked_not_assumed_away() {
    for (expression, obligation) in [
        ("24'd0 - remaining", "rank decreases"),
        ("24'bx", "rank expression is known"),
    ] {
        let loaded = fixture(
            "expression_progress",
            &format!(
                "(* vig_rank, vig_region=\"Any\" *) property Distance; {expression}; endproperty"
            ),
            true,
        );
        let report = verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Declarations,
            &solver(None),
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::CertificateRejected);
        assert!(
            report
                .checks
                .iter()
                .any(|c| c.name.contains(obligation) && c.answer.status == Status::Sat)
        );
    }
}

#[test]
fn a_rank_cannot_prove_a_cycle_by_binding_only_one_of_its_nodes() {
    let request = CompileRequest {
        allow_hierarchical_const: false,
        source_files: vec![format!(
            "{}/tests/fixtures/liveness.sv",
            env!("CARGO_MANIFEST_DIR")
        )],
        top_modules: vec!["alternating_bad".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    };
    let model = r#"(* vig_target="Goal_A" *) module Model;
        (* vig_node, vig_initial *) property A; !q; endproperty
        (* vig_node *) property B; q; endproperty
        (* vig_edge, vig_from="A", vig_to="A" *) property AA; 1'b1; endproperty
        (* vig_edge, vig_from="A", vig_to="B" *) property AB; 1'b1; endproperty
        (* vig_edge, vig_from="B", vig_to="A" *) property BA; 1'b1; endproperty
        (* vig_edge, vig_from="B", vig_to="B" *) property BB; 1'b1; endproperty
        (* vig_rank, vig_region="A" *) property Distance; 1'b0; endproperty
    endmodule"#;
    let loaded = lower_with_model(&request, model, "partial.sva").unwrap();
    let error = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(None),
    )
    .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("complete reachable goal-avoiding SCC")
    );
    let loaded = lower_with_model(
        &request,
        &model.replace("vig_region=\"A\"", "vig_region=\"A,B\""),
        "whole.sva",
    )
    .unwrap();
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::CertificateRejected);
}

#[test]
fn missing_or_duplicate_local_certificates_do_not_prove_all_sccs() {
    let missing =
        lfsr_with(r#"(* vig_rank, vig_region="Zero" *) property Recovery; 1'b0; endproperty"#);
    assert_eq!(
        verify(
            &missing.design.design,
            &missing.graph,
            common::lfsr_initial(&missing.design.design),
            &solver(None)
        )
        .unwrap()
        .verdict,
        Verdict::NeedsCertificate
    );
    let duplicate = lfsr_with(
        r#"
        (* vig_rank, vig_region="Zero" *) property R1; 1'b0; endproperty
        (* vig_rank, vig_region="Zero" *) property R2; 1'b0; endproperty
    "#,
    );
    assert!(
        verify(
            &duplicate.design.design,
            &duplicate.graph,
            common::lfsr_initial(&duplicate.design.design),
            &solver(None)
        )
        .unwrap_err()
        .to_string()
        .contains("multiple rank certificates")
    );
}

#[test]
fn sampled_success_allows_rank_reset_but_waiting_does_not() {
    let loaded = try_fixture_task(
        "progress",
        r#"(* vig_rank, vig_region="Any" *) property Distance; 3'd4 - 3'(q); endproperty"#,
        true,
        "always_comb Enabled: assume (rst_n);",
    )
    .unwrap();
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::Proven, "{report:?}");
}

#[test]
fn unconfigured_clocks_and_active_disable_cannot_silently_prove_recurrence() {
    let missing = fixture("progress", "", false);
    let error = vigil::liveness::verify(
        &missing.design.design,
        &missing.graph,
        InitialState::Declarations,
        &[],
        Default::default(),
        &solver(None),
    )
    .unwrap_err();
    assert!(error.to_string().contains("clock"));
    let loaded = fixture("progress", "", true);
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::CertificateRejected);
    assert!(
        report
            .checks
            .iter()
            .any(|c| c.name.starts_with("disable inactive") && c.answer.status == Status::Sat)
    );
}

#[test]
fn transient_goals_and_sampling_mismatches_require_a_stronger_supported_model() {
    for (top, failed) in [
        ("transient_goal", "goal retention between target events"),
        ("clock_value_goal", "goal sampling alignment"),
    ] {
        let loaded = fixture(top, "", true);
        let report = verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Declarations,
            &solver(None),
        )
        .unwrap();
        assert_eq!(report.verdict, Verdict::CertificateRejected);
        assert!(
            report
                .checks
                .iter()
                .any(|c| c.name == failed && c.answer.status == Status::Sat)
        );
    }
}

#[test]
fn an_always_satisfied_target_needs_no_rank_and_no_bad_scc() {
    let loaded = fixture("trivial_goal", "", true);
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::Proven);
    assert!(report.bad_components.is_empty());
}

#[test]
fn solver_nonanswers_never_prove_liveness() {
    let loaded = lfsr();
    let unavailable = Portfolio::new(Config::new("/nonexistent/vigil-worker")).unwrap();
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        common::lfsr_initial(&loaded.design.design),
        &unavailable,
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::Inconclusive);
}

#[test]
fn bad_suffix_reachability_may_pass_through_a_goal_node() {
    let loaded = lower_with_model(&CompileRequest {
        allow_hierarchical_const: false,
        source_files: vec![format!("{}/tests/fixtures/liveness.sv", env!("CARGO_MANIFEST_DIR"))],
        top_modules: vec!["eventual_bad_suffix".into()], include_dirs: vec![], defines: vec![], parameters: vec![],
    }, r#"(* vig_target="Goal_A" *) module Model;
        (* vig_node, vig_initial *) property Goal; q; endproperty
        (* vig_node *) property Bad; !q; endproperty
        (* vig_edge, vig_from="Goal", vig_to="Goal", vig_transitions="T0" *) property Wait; 1'b1; endproperty
        (* vig_edge, vig_from="Goal", vig_to="Bad", vig_transitions="T0" *) property Leave; 1'b1; endproperty
        (* vig_edge, vig_from="Bad", vig_to="Bad", vig_transitions="T0" *) property Stay; 1'b1; endproperty
    endmodule"#, "bad_suffix.sva").unwrap();
    let report = verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Declarations,
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::NeedsCertificate);
    assert_eq!(report.bad_components, [vec!["Bad".to_string()]]);
}

#[test]
fn vacuous_initial_domain_never_becomes_a_liveness_proof() {
    let loaded = fixture("trivial_goal", "", true);
    let mut system = vigil::liveness::prepare(
        &loaded.design.design,
        &loaded.graph,
        &common::fixture_clocks(&loaded.design.design),
        Default::default(),
    )
    .unwrap();
    let initial = system.formula.boolean(false);
    let report = vigil::liveness::verify_progress(
        &loaded.design.design,
        &loaded.graph,
        &mut system,
        initial,
        &solver(None),
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    assert_eq!(
        report.coverage.verdict,
        vigil::verification::Verdict::InconsistentInitial
    );
}
