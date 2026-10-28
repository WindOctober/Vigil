use vigil::ffi::CompileRequest;
use vigil::frontend::LoweredModel;
use vigil::liveness::{ProgressReport, Verdict, prepare, verify_progress};
use vigil::solver::{Backend, Config, Portfolio, Status};
use vigil::verification::Frame;

fn solver(backend: Option<Backend>) -> Portfolio {
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    if let Some(backend) = backend {
        config.backends = vec![backend];
    }
    Portfolio::new(config).unwrap()
}

// Test-only source construction. Premises remain ordinary RTL compilation input.
fn lower_with_environment(
    request: &CompileRequest,
    model: &str,
    path: &str,
    members: &str,
    progress: bool,
) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut source = std::fs::read_to_string(&request.source_files[0]).unwrap();
    let start = source
        .find(&format!("module {}", request.top_modules[0]))
        .unwrap();
    let end = start + source[start..].find("endmodule").unwrap();
    let fairness = if progress {
        "ClockProgress: assume property (@(posedge clk) s_nexttime 1'b1);"
    } else {
        ""
    };
    source.insert_str(end, &format!("\n{members}\n{fairness}\n"));
    let dir = std::env::temp_dir().join(format!(
        "vigil-progress-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&dir).unwrap();
    let input = dir.join("design.sv");
    std::fs::write(&input, source).unwrap();
    let modified = CompileRequest {
        source_files: vec![input.to_string_lossy().into_owned()],
        include_dirs: request.include_dirs.clone(),
        defines: request.defines.clone(),
        top_modules: request.top_modules.clone(),
        parameters: request.parameters.clone(),
    };
    let result = vigil::frontend::lower_with_model(&modified, model, path);
    std::fs::remove_dir_all(dir).unwrap();
    result
}

fn lower_with_model(
    request: &CompileRequest,
    model: &str,
    path: &str,
) -> Result<LoweredModel, vigil::frontend::FrontendError> {
    lower_with_environment(request, model, path, "", true)
}

// Explicit test boundaries: arbitrary known LFSR state; declaration values for
// the remaining fixtures. This does not infer reset or execute initial processes.
fn verify(
    design: &vigil::vir::Design,
    graph: &vigil::abstraction::Graph,
    solver: &Portfolio,
) -> Result<ProgressReport, vigil::solver::Error> {
    let mut system = prepare(design, graph)?;
    let initial = if let Some(update) = system
        .updates
        .iter()
        .find(|u| design.signal(u.signal).name == "lfsr_q")
    {
        let q = update.before.clone();
        let zero = system.formula.bits(q.width(), 0);
        system.formula.eq(q.special(), zero)
    } else {
        system.declaration_initial.clone()
    };
    verify_progress(design, graph, &mut system, initial, solver)
}

fn load_lfsr(model: &str) -> LoweredModel {
    let root = env!("CARGO_MANIFEST_DIR");
    vigil::frontend::lower_with_model(
        &CompileRequest {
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
    )
    .unwrap()
}

fn lfsr_with(extra: &str) -> LoweredModel {
    // Negative tests retain the authoritative contract and graph, replacing only ranks.
    let prefix = include_str!("../examples/lfsr.sva")
        .split("    (* vig_rank")
        .next()
        .unwrap();
    load_lfsr(&format!("{prefix}{extra}\nendmodule"))
}

fn lfsr() -> LoweredModel {
    lfsr_with("")
}

fn lfsr_ranked() -> LoweredModel {
    load_lfsr(include_str!("../examples/lfsr.sva"))
}

#[test]
fn lfsr_recurrence_from_arbitrary_known_state_is_checked_on_every_backend() {
    let loaded = lfsr_ranked();
    for backend in Backend::ALL {
        let report = verify(&loaded.design.design, &loaded.graph, &solver(Some(backend))).unwrap();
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
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
    assert_eq!(report.verdict, Verdict::NeedsCertificate);
    assert_eq!(report.bad_components.len(), 2);
}

#[test]
fn invalid_descent_returns_a_local_certificate_witness() {
    let loaded =
        lfsr_with(r#"(* vig_rank, vig_region="Orbit" *) property BadRank; 8'd0; endproperty"#);
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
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
    try_fixture_environment(top, extra, progress, "")
}

fn try_fixture_environment(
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
    lower_with_environment(
        &CompileRequest {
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
        environment_members,
        progress,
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
        let report = verify(&loaded.design.design, &loaded.graph, &solver(Some(backend))).unwrap();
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
        let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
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
fn rank_parser_rejects_signed_temporal_effectful_and_misbound_expressions() {
    for expression in ["int'(q)", "$past(q)", "q++", "(q = 0)", "q ##1 q"] {
        assert!(try_fixture("progress", &format!(
            "(* vig_rank, vig_region=\"Any\" *) property Distance; {expression}; endproperty"
        ), true).is_err(), "{expression}");
    }
    for binding in ["Missing", "Any,Any", "Any,"] {
        assert!(try_fixture("progress", &format!(
            "(* vig_rank, vig_region=\"{binding}\" *) property Distance; 3'd4 - 3'(q); endproperty"
        ), true).is_err());
    }
    assert!(
        try_fixture(
            "progress",
            r#"(* vig_rank, vig_region="Any", vig_transitions="none" *)
        property Distance; 3'd4 - 3'(q); endproperty"#,
            true
        )
        .is_err()
    );
    assert!(
        try_fixture(
            "progress",
            "(* vig_node *) property NotBoolean; 8'd3; endproperty",
            true
        )
        .is_err()
    );
}

#[test]
fn a_rank_cannot_prove_a_cycle_by_binding_only_one_of_its_nodes() {
    let request = CompileRequest {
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
    let error = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap_err();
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
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
    assert_eq!(report.verdict, Verdict::CertificateRejected);
}

#[test]
fn missing_or_duplicate_local_certificates_do_not_prove_all_sccs() {
    let missing =
        lfsr_with(r#"(* vig_rank, vig_region="Zero" *) property Recovery; 1'b0; endproperty"#);
    assert_eq!(
        verify(&missing.design.design, &missing.graph, &solver(None))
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
        verify(&duplicate.design.design, &duplicate.graph, &solver(None))
            .unwrap_err()
            .to_string()
            .contains("multiple rank certificates")
    );
}

#[test]
fn sampled_success_allows_rank_reset_but_waiting_does_not() {
    let loaded = try_fixture_environment(
        "progress",
        r#"(* vig_rank, vig_region="Any" *) property Distance; 3'd4 - 3'(q); endproperty"#,
        true,
        "always_comb Enabled: assume (rst_n);",
    )
    .unwrap();
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
    assert_eq!(report.verdict, Verdict::Proven, "{report:?}");
}

#[test]
fn missing_fairness_and_active_disable_cannot_silently_prove_recurrence() {
    let missing = fixture("progress", "", false);
    let error = verify(&missing.design.design, &missing.graph, &solver(None)).unwrap_err();
    assert!(error.to_string().contains("progress of the target clock"));
    let loaded = fixture("progress", "", true);
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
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
        let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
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
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
    assert_eq!(report.verdict, Verdict::Proven);
    assert!(report.bad_components.is_empty());
}

#[test]
fn solver_nonanswers_never_prove_liveness() {
    let loaded = lfsr();
    let unavailable = Portfolio::new(Config::new("/nonexistent/vigil-worker")).unwrap();
    let report = verify(&loaded.design.design, &loaded.graph, &unavailable).unwrap();
    assert_eq!(report.verdict, Verdict::Inconclusive);
}

#[test]
fn bad_suffix_reachability_may_pass_through_a_goal_node() {
    let loaded = lower_with_model(&CompileRequest {
        source_files: vec![format!("{}/tests/fixtures/liveness.sv", env!("CARGO_MANIFEST_DIR"))],
        top_modules: vec!["eventual_bad_suffix".into()], include_dirs: vec![], defines: vec![], parameters: vec![],
    }, r#"(* vig_target="Goal_A" *) module Model;
        (* vig_node, vig_initial *) property Goal; q; endproperty
        (* vig_node *) property Bad; !q; endproperty
        (* vig_edge, vig_from="Goal", vig_to="Goal", vig_transitions="T0" *) property Wait; 1'b1; endproperty
        (* vig_edge, vig_from="Goal", vig_to="Bad", vig_transitions="T0" *) property Leave; 1'b1; endproperty
        (* vig_edge, vig_from="Bad", vig_to="Bad", vig_transitions="T0" *) property Stay; 1'b1; endproperty
    endmodule"#, "bad_suffix.sva").unwrap();
    let report = verify(&loaded.design.design, &loaded.graph, &solver(None)).unwrap();
    assert_eq!(report.verdict, Verdict::NeedsCertificate);
    assert_eq!(report.bad_components, [vec!["Bad".to_string()]]);
}

#[test]
fn vacuous_initial_domain_never_becomes_a_liveness_proof() {
    let loaded = fixture("trivial_goal", "", true);
    let mut system = prepare(&loaded.design.design, &loaded.graph).unwrap();
    let initial = system.formula.boolean(false);
    let report = verify_progress(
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
