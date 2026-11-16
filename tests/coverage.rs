mod common;

use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::transition::TransitionSystem;
use vigil::verification::{CoverageReport, Frame, Obligation, Verdict, verify_coverage};

const TOGGLE: &str = r#"
    (* vig_node, vig_initial *) property Zero; q == 0; endproperty
    (* vig_node *) property One; q == 1; endproperty
    (* vig_edge, vig_from="Zero", vig_to="Zero" *) property ZZ; 1'b1; endproperty
    (* vig_edge, vig_from="Zero", vig_to="One" *) property ZO; 1'b1; endproperty
    (* vig_edge, vig_from="One", vig_to="Zero" *) property OZ; 1'b1; endproperty
    (* vig_edge, vig_from="One", vig_to="One" *) property OO; 1'b1; endproperty
"#;

fn solver() -> Portfolio {
    Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap()
}

fn load(members: &str, defines: &[&str]) -> LoweredModel {
    lower_with_model(
        &CompileRequest {
            allow_hierarchical_const: false,
            source_files: vec![format!(
                "{}/tests/fixtures/coverage.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            top_modules: vec!["coverage_toggle".into()],
            include_dirs: vec![],
            defines: defines.iter().map(|s| (*s).into()).collect(),
            parameters: vec![],
        },
        &format!("module Model; {members} endmodule"),
        "coverage.sva",
    )
    .unwrap()
}

fn check(
    loaded: &LoweredModel,
    solver: &Portfolio,
    initial: impl FnOnce(&mut TransitionSystem) -> BoolTerm,
) -> Result<CoverageReport, vigil::solver::Error> {
    let mut system = TransitionSystem::with_expressions(
        &loaded.design.design,
        &loaded.graph.state_expressions(),
    )
    .unwrap();
    let initial = initial(&mut system);
    verify_coverage(
        &loaded.design.design,
        &loaded.graph,
        &mut system,
        initial,
        solver,
    )
}

fn run(members: &str) -> CoverageReport {
    check(&load(members, &[]), &solver(), |s| {
        s.declaration_initial.clone()
    })
    .unwrap()
}

#[test]
fn every_concrete_transition_requires_collective_successor_coverage() {
    let explicit = TOGGLE.replace("(* vig_edge,", "(* vig_edge, vig_transitions=\"T0\",");
    assert_eq!(run(&explicit).verdict, Verdict::Proven);
    let missing = explicit.replace(
        "vig_transitions=\"T0\", vig_from=\"Zero\", vig_to=\"One\"",
        "vig_transitions=\"none\", vig_from=\"Zero\", vig_to=\"One\"",
    );
    let report = run(&missing);
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    let failure = report
        .checks
        .iter()
        .find(|c| c.name == "Zero successor coverage")
        .unwrap();
    assert_eq!(failure.transition.unwrap().0, 0);
    assert!(
        failure
            .witness
            .iter()
            .any(|v| v.name == "q" && v.frame == Frame::After && v.bits == "1")
    );
    let unknown = load(&explicit.replace("\"T0\"", "\"T999\""), &[]);
    assert!(
        check(&unknown, &solver(), |s| s.declaration_initial.clone())
            .unwrap_err()
            .to_string()
            .contains("unknown concrete transition T999")
    );
}

#[test]
fn missing_self_loops_and_unknown_or_false_guards_cannot_filter_rtl_steps() {
    for broken in [
        TOGGLE.replace("property ZZ; 1'b1;", "property ZZ; 1'b0;"),
        TOGGLE.replace("property ZO; 1'b1;", "property ZO; 1'bx;"),
        TOGGLE.replace("property OZ; 1'b1;", "property OZ; 1'b0;"),
    ] {
        let report = run(&broken);
        assert_eq!(report.verdict, Verdict::CoverageFailed);
        assert!(
            report
                .checks
                .iter()
                .any(|c| matches!(c.obligation, Obligation::SuccessorCoverage(_))
                    && c.answer.status == Status::Sat)
        );
    }
}

#[test]
fn initial_labels_do_not_restrict_the_supplied_initial_set_or_later_steps() {
    let loaded = load(TOGGLE, &[]);
    assert_eq!(
        check(&loaded, &solver(), |s| s.declaration_initial.clone())
            .unwrap()
            .verdict,
        Verdict::Proven
    );
    let report = check(&loaded, &solver(), |s| {
        let before = s.updates[0].before.clone();
        let one = s.formula.logic_known(1, 1, false);
        s.formula.same_value(before, one)
    })
    .unwrap();
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    assert!(
        report
            .checks
            .iter()
            .any(|c| c.obligation == Obligation::InitialCoverage && c.answer.status == Status::Sat)
    );
    assert_eq!(
        check(&loaded, &solver(), |s| s.formula.boolean(false))
            .unwrap()
            .verdict,
        Verdict::InconsistentInitial
    );
}

#[test]
fn input_guards_use_before_values_and_successors_use_after_values() {
    let graph = r#"
        (* vig_node, vig_initial *) property Low; !gate; endproperty
        (* vig_node, vig_initial *) property High; gate; endproperty
        (* vig_edge, vig_from="Low", vig_to="Low" *) property LL; !gate; endproperty
        (* vig_edge, vig_from="High", vig_to="High" *) property HH; gate; endproperty
    "#;
    let report = run(graph);
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    let failure = report
        .checks
        .iter()
        .find(|c| c.name == "Low successor coverage")
        .unwrap();
    for (frame, bits) in [(Frame::Before, "0"), (Frame::After, "1")] {
        assert!(
            failure
                .witness
                .iter()
                .any(|v| v.name == "enable" && v.frame == frame && v.bits == bits)
        );
    }
    let complete = format!(
        r#"{graph}
        (* vig_edge, vig_from="Low", vig_to="High" *) property LH; !gate; endproperty
        (* vig_edge, vig_from="High", vig_to="Low" *) property HL; gate; endproperty"#
    );
    assert_eq!(run(&complete).verdict, Verdict::Proven);
}

#[test]
fn source_premises_constrain_their_own_boundaries_not_all_steps_indiscriminately() {
    let graph = r#"
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; !enable; endproperty"#;
    for (defines, verdict) in [
        (vec![], Verdict::CoverageFailed),
        (vec!["COVERAGE_ENV_DISABLED"], Verdict::Proven),
        (vec!["COVERAGE_ENV_SAMPLED"], Verdict::CoverageFailed),
        (vec!["COVERAGE_ENV_FALSE"], Verdict::InconsistentInitial),
    ] {
        let loaded = load(graph, &defines);
        let report = check(&loaded, &solver(), |s| s.declaration_initial.clone()).unwrap();
        assert_eq!(report.verdict, verdict, "{defines:?}");
    }
}

#[test]
fn overlapping_nodes_and_empty_step_domains_are_not_spurious_failures() {
    let graph = r#"
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_node *) property Zero; q == 0; endproperty
        (* vig_node *) property Empty; 1'b0; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property AA; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Zero" *) property AZ; 1'b1; endproperty
        (* vig_edge, vig_from="Zero", vig_to="Any" *) property ZA; 1'b1; endproperty"#;
    let report = run(graph);
    assert_eq!(report.verdict, Verdict::Proven);
    assert!(
        report
            .checks
            .iter()
            .any(|c| c.name == "Empty step domain" && c.answer.status == Status::Unsat)
    );
}

#[test]
fn solver_failure_is_inconclusive() {
    let unavailable = Portfolio::new(Config::new("/nonexistent/vigil-worker")).unwrap();
    let report = check(&load(TOGGLE, &[]), &unavailable, |s| {
        s.declaration_initial.clone()
    })
    .unwrap();
    assert_eq!(report.verdict, Verdict::Inconclusive);
}

#[test]
fn lfsr_coverage_is_conditional_on_the_supplied_initial_relation_on_all_backends() {
    let root = env!("CARGO_MANIFEST_DIR");
    let request = CompileRequest {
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
    };
    let source = common::lfsr_model();
    let loaded = lower_with_model(&request, source, "lfsr.sva").unwrap();
    // These are explicit test boundaries, not inferred RTL power-up or reset states.
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        let known = check(&loaded, &solver, |s| {
            let q = s
                .updates
                .iter()
                .find(|u| loaded.design.design.signal(u.signal).name == "lfsr_q")
                .unwrap()
                .before
                .clone();
            let zero = s.formula.bits(q.width(), 0);
            s.formula.eq(q.special(), zero)
        })
        .unwrap();
        assert_eq!(known.verdict, Verdict::Proven, "{backend:?}");
        let unknown = check(&loaded, &solver, |s| {
            let q = s
                .updates
                .iter()
                .find(|u| loaded.design.design.signal(u.signal).name == "lfsr_q")
                .unwrap()
                .before
                .clone();
            let x = s.formula.logic_x(q.width(), false);
            s.formula.same_value(q, x)
        })
        .unwrap();
        assert_eq!(unknown.verdict, Verdict::CoverageFailed, "{backend:?}");
        assert!(unknown.checks.iter().any(|c| {
            c.obligation == Obligation::InitialCoverage
                && c.witness
                    .iter()
                    .any(|v| v.name == "lfsr_q" && v.bits.contains('x'))
        }));
    }
    let broken = source.replace(
        "property ReturnSeed;\n        1'b1;",
        "property ReturnSeed;\n        1'b0;",
    );
    let loaded = lower_with_model(&request, &broken, "broken.sva").unwrap();
    let report = check(&loaded, &solver(), |s| s.formula.boolean(true)).unwrap();
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    assert!(report.checks.iter().any(|c| {
        c.name == "Orbit successor coverage"
            && c.answer.status == Status::Sat
            && c.witness
                .iter()
                .any(|v| v.name == "lfsr_q" && v.frame == Frame::After && v.bits == "00000001")
    }));
}
