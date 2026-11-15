mod common;
use vigil::ffi::CompileRequest;
use vigil::solver::{Config, Portfolio};
use vigil::verification::{InitialState, Verdict, verify};

fn request() -> CompileRequest {
    CompileRequest {
        allow_hierarchical_const: false,
        source_files: vec![format!(
            "{}/tests/fixtures/abstraction_coverage.sv",
            env!("CARGO_MANIFEST_DIR")
        )],
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec!["coverage_toggle".into()],
        parameters: vec![],
    }
}

const GRAPH: &str = r#"module Model;
    (* vig_node, vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; !enable; endproperty
endmodule"#;

fn check(source: &str) -> vigil::verification::Report {
    let loaded = common::lower(
        &request(),
        GRAPH,
        "environment.sva",
        Some(&common::rtl(source)),
    )
    .unwrap();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Auto,
        &solver,
    )
    .unwrap()
}

#[test]
fn source_assumptions_are_enforced_and_clocked_assumptions_do_not_constrain_stuttering() {
    assert_eq!(check("").verdict, Verdict::CoverageFailed);
    assert_eq!(
        check("always_comb Enabled: assume (!enable);").verdict,
        Verdict::Proven
    );
    let report = check("Enabled: assume property (@(posedge clk) !enable);");
    assert_eq!(report.verdict, Verdict::CoverageFailed);
    assert_eq!(report.sampled_assumptions, ["Enabled"]);
    assert!(report.persistent_assumptions.is_empty());
    assert_eq!(
        check("initial Enabled: assume (!enable);").verdict,
        Verdict::CoverageFailed
    );
    assert_eq!(
        check("always_comb Impossible: assume (1'b0);").verdict,
        Verdict::InconsistentInitial
    );
}
