use vigil::ffi::CompileRequest;
use vigil::initialization::InitialState;
use vigil::solver::{Config, Portfolio};
use vigil::verification::task::Task;

#[test]
fn fixed_obligations_bind_monitor_instances_and_reject_ambiguous_targets() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    let source = r#"
        module monitor(input bit clk);
            Tick: assume property (@(posedge clk) s_nexttime 1'b1);
            if (1) begin : generated
                Goal: assert property (@(posedge clk) s_eventually 1'b1);
            end
        endmodule
        module dut(input bit clk);
        endmodule
        bind dut monitor mon(.clk(clk));
    "#;
    std::fs::write(&path, source).unwrap();
    let request = CompileRequest {
        source_files: vec![path.to_string_lossy().into_owned()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec!["dut".into()],
        parameters: vec![],
    };
    let problem = Task::new(
        request.clone(),
        "Goal".into(),
        InitialState::Auto,
        vec!["clk".into()],
        Default::default(),
    )
    .unwrap();
    let context = dir.path().join("context");
    vigil::workspace::write_context(&problem, &context).unwrap();
    let context = std::fs::read_to_string(context.join("obligation.txt")).unwrap();
    assert!(
        context.contains("Fixed proof scope (vig_scope): \"dut.mon\""),
        "{context}"
    );
    let proof = r#"(* vig_scope="dut.mon", vig_target="Goal" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Stay; 1'b1; endproperty
    endmodule"#;
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let result = vigil::reporting::coverage(&problem.check_coverage(proof, &solver).unwrap());
    assert_eq!(result["verdict"], "Proven", "{result}");
    assert!(problem.lower(&proof.replace("dut.mon", "dut")).is_err());

    std::fs::write(
        &path,
        source.replace(
            "module dut(input bit clk);",
            "module dut(input bit clk); Goal: assert property (@(posedge clk) s_eventually 1'b1);",
        ),
    )
    .unwrap();
    let error = Task::new(
        request,
        "Goal".into(),
        InitialState::Auto,
        vec!["clk".into()],
        Default::default(),
    )
    .err()
    .unwrap();
    assert!(error.contains("exactly one RTL assertion"), "{error}");
}
