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
    let index: serde_json::Value =
        serde_json::from_slice(&std::fs::read(context.join("index.json")).unwrap()).unwrap();
    let sources = index["sources"].as_object().unwrap();
    let (copy, _) = sources
        .iter()
        .find(|(_, file)| file.as_str() == path.to_str())
        .unwrap();
    assert_eq!(std::fs::read_to_string(context.join(copy)).unwrap(), source);
    assert_eq!(index["top"], serde_json::json!(["dut"]));
    assert_eq!(index["simulation"]["filelist"], "sim.f");
    let sim_f = std::fs::read_to_string(context.join("sim.f")).unwrap();
    assert!(sim_f.contains("-DFINITE_REPLAY"), "{sim_f}");
    assert!(sim_f.contains(path.to_str().unwrap()), "{sim_f}");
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

#[test]
fn signals_tsv_lists_elaborated_generate_paths_roles_and_types() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("gen_design.sv");
    let source = r#"
        typedef struct {
            logic valid;
            logic [2:0] tag;
        } req_t;
        module dut(input logic clk, input logic en);
            req_t reqsave;
            logic [7:0] mem [0:3];
            wire active = en & reqsave.valid;
            for (genvar i = 0; i < 2; i++) begin : gen_lane
                logic [3:0] cnt;
                always_ff @(posedge clk) cnt <= cnt + {3'b0, en};
            end
            if (1) begin
                logic flag;
                always_ff @(posedge clk) flag <= en;
            end
            always_ff @(posedge clk) begin
                reqsave.valid <= en;
                reqsave.tag <= 3'd0;
                mem[0] <= 8'd0;
            end
            Goal: assert property (@(posedge clk) s_eventually 1'b1);
        endmodule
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
        request,
        "Goal".into(),
        InitialState::Auto,
        vec!["clk".into()],
        Default::default(),
    )
    .unwrap();
    let context = dir.path().join("context");
    vigil::workspace::write_context(&problem, &context).unwrap();
    let tsv = std::fs::read_to_string(context.join("signals.tsv")).unwrap();
    assert!(tsv.starts_with("# scope=dut\t"), "{tsv}");
    assert!(tsv.contains("\nen\tin\tlogic\n"), "{tsv}");
    assert!(tsv.contains("\nactive\twire\tlogic\n"), "{tsv}");
    assert!(
        tsv.contains("\nreqsave\treg\tstruct{valid:logic,tag:logic[2:0]}\n"),
        "{tsv}"
    );
    assert!(
        tsv.contains("\nmem\treg\tunpacked[0:3] of logic[7:0]\n"),
        "{tsv}"
    );
    assert!(
        tsv.contains("\ngen_lane[0].cnt\treg\tlogic[3:0]\n"),
        "{tsv}"
    );
    assert!(
        tsv.contains("\ngen_lane[1].cnt\treg\tlogic[3:0]\n"),
        "{tsv}"
    );
    // Extract the unnamed generate block path directly from signals.tsv and bind it in Slang.
    let flag_path = tsv
        .lines()
        .find_map(|line| line.split('\t').next().filter(|p| p.ends_with(".flag")))
        .expect("unnamed generate block flag missing from signals.tsv");
    let proof = format!(
        r#"(* vig_scope="dut", vig_target="Goal" *) module Proof;
        (* vig_node, vig_initial *) property Any; ({flag_path} === {flag_path}) && (gen_lane[0].cnt === gen_lane[0].cnt) && (reqsave.valid === reqsave.valid); endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Stay; 1'b1; endproperty
    endmodule"#
    );
    assert!(problem.lower(&proof).is_ok(), "failed to bind {flag_path}");
}
