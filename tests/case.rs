mod common;

use serde_json::{Value, json};
use std::path::Path;
use std::process::Command;
use vigil::case::Case;
use vigil::initialization::InitialState;
use vigil::solver::{Config, Portfolio};

fn case() -> Case {
    Case::read(Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/cases/LIV-000422/vigil.toml"
    )))
    .unwrap()
}

#[test]
fn task_projects_static_observers_but_not_premises_or_executable_actions() {
    let dir = tempfile::tempdir().unwrap();
    let sv = dir.path().join("test.sv");
    let config = dir.path().join("vigil.toml");
    std::fs::write(
        &config,
        r#"version = 1
design = { top = "dut", files = ["test.sv"] }
verify = { targets = "all" }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    let source = r#"module dut(input bit clk, en, data, output bit sticky);
        default clocking cb @(posedge clk); endclocking
        property capture;
            bit saved;
            (en, saved = data) ##1 (en, saved = !saved) |=> data == saved;
        endproperty
        Other: assert property (capture);
        Diagnostic: assert property (capture) else $warning("en=%b", en);
        Cover: cover property (capture);
        Environment: assume property (en);
        Goal: assert property (s_eventually data);
    endmodule"#;
    std::fs::write(&sv, source).unwrap();
    let describe = |target: Option<&str>| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_vigil"));
        cmd.arg("--case").arg(&config).arg("--describe-logic");
        if let Some(t) = target {
            cmd.args(["--logic-target", t]);
        }
        cmd.output().unwrap()
    };
    let out = describe(Some("Goal"));
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_ne!(report["original_temporal_assumptions"], "True");
    for selected in [None, Some("Other")] {
        let out = describe(selected);
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("local"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let case = Case::read(&config).unwrap();
    let task = case.task("Goal".into()).unwrap();
    let graph = r#"(* vig_scope="dut", vig_target="Goal" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        endmodule"#;
    let lowered = task.lower(graph).unwrap();
    let names: Vec<_> = lowered
        .design
        .design
        .properties()
        .iter()
        .map(|p| p.name.as_str())
        .collect();
    assert_eq!(names, ["Environment", "Goal"]);

    for item in [
        "Other: assume property (capture);",
        "Other: restrict property (capture);",
        "Other: assert property (capture) else sticky <= 1;",
    ] {
        std::fs::write(
            &sv,
            source.replace("Other: assert property (capture);", item),
        )
        .unwrap();
        assert!(!describe(Some("Goal")).status.success(), "{item}");
    }
}

#[test]
fn compact_case_compiles_local_sources_with_explicit_options_and_targets() {
    let temp = tempfile::tempdir().unwrap();
    let directory = temp.path().join("cases/LIV-000001");
    std::fs::create_dir_all(directory.join("include")).unwrap();
    std::fs::write(directory.join("include/step.svh"), "`define STEP 1\n").unwrap();
    std::fs::write(
        directory.join("design.sv"),
        r#"
`include "step.svh"
module dut #(parameter int WIDTH = 1)(input logic clk);
    logic [WIDTH-1:0] q = '0;
    always_ff @(posedge clk) q <= q + `STEP;
`ifdef ENABLE_TARGET
    Recurrence: assert property (@(posedge clk) s_eventually q == '0);
`endif
endmodule
"#,
    )
    .unwrap();
    let mut config = json!({
        "version":1,"verify":{"targets":["Recurrence"]}, "clock":[{"signal":"clk"}], "design":{"top":"dut","files":["design.sv"],
        "include_dirs": ["include"], "defines": ["ENABLE_TARGET"],
        "parameters": {"WIDTH": 3}}
    });
    let path = directory.join("vigil.toml");
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    let case = Case::read(&path).unwrap();
    let design = vigil::frontend::lower(&case.request).unwrap();
    assert_eq!(case.targets.select(&design.design).unwrap(), ["Recurrence"]);
    assert_eq!(
        case.initialization.resolve(&design.design).unwrap(),
        InitialState::Auto
    );
    let original = config.clone();
    for clocks in [
        json!([]),
        json!([{"signal":"clk"}, {"signal":"clk"}]),
        json!([{"signal":""}]),
        json!("clk"),
    ] {
        config["clock"] = clocks;
        std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
        assert!(Case::read(&path).is_err());
    }
    config = original.clone();
    config.as_object_mut().unwrap().remove("clock");
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    assert!(
        Case::read(&path)
            .err()
            .unwrap()
            .contains("missing field `clock`")
    );
    config = original.clone();
    config["unsupported_requirements"] = json!(["The upstream reset sequence is not represented"]);
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    assert!(
        Case::read(&path)
            .err()
            .unwrap()
            .contains("upstream reset sequence")
    );
    config = original.clone();
    config["clocking"] = json!("automatic");
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    assert!(Case::read(&path).err().unwrap().contains("unknown field"));
    config = original;
    config["assumptions"] = json!(["q == 0"]);
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    assert!(Case::read(&path).err().unwrap().contains("unknown field"));
}

#[test]
fn neuralmc_and_autosva_cases_compile_through_the_native_frontend() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("benchmark/Liveness/cases");
    let mut failures = Vec::new();
    for entry in std::fs::read_dir(root).unwrap() {
        let directory = entry.unwrap();
        if !directory.file_name().to_string_lossy().starts_with("LIV-") {
            continue;
        }
        let path = directory.path().join("vigil.toml");
        let case = Case::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let config: toml::Value = toml::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        if !matches!(config["suite"].as_str(), Some("neuralmc" | "autosva")) {
            continue;
        }
        let compiled = vigil::ffi::compile(&case.request).unwrap();
        if !compiled.ok {
            failures.push(format!("{}: {}", case.id, compiled.diagnostics.join("\n")));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn target_context_does_not_dispatch_a_temporal_proof_rule() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("design.sv"),
        r#"
        module dut(input bit clk, request, response);
            Response: assert property (@(posedge clk) request |-> s_eventually response);
            Persistence: assert property (@(posedge clk) s_eventually always response);
            Impossible: assert property (@(posedge clk) s_eventually 1'b0);
        endmodule
    "#,
    )
    .unwrap();
    let config = dir.path().join("vigil.toml");
    std::fs::write(
        &config,
        r#"version = 1
design = { top = "dut", files = ["design.sv"] }
verify = { targets = "all" }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(&config)
        .arg("--output-dir")
        .arg(dir.path().join("context"))
        .env("VIGIL_CODEX_BIN", "/nonexistent/codex")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("no property proof was performed"));
    for name in ["Response", "Persistence", "Impossible"] {
        assert!(
            dir.path()
                .join("context")
                .join(name)
                .join("obligation.txt")
                .is_file()
        );
    }
    let task = Case::read(&config)
        .unwrap()
        .task("Impossible".into())
        .unwrap();
    let graph = r#"(* vig_target="Impossible" *) module Graph;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Loop; 1'b1; endproperty
    endmodule"#;
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let report = vigil::reporting::coverage(&task.check_coverage(graph, &solver).unwrap());
    assert_eq!(report["verdict"], "Proven");
    assert_eq!(report["component"], "abstraction_coverage");
    assert_eq!(report["property_proved"], false);
}

#[test]
fn case_certificate_is_checked_against_the_fixed_source_contract() {
    let dir = tempfile::tempdir().unwrap();
    let candidate = dir.path().join("candidate.sva");
    std::fs::write(&candidate, common::lfsr_model()).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .args([
            "--case",
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/benchmark/Liveness/cases/LIV-000422/vigil.toml"
            ),
            "--verify-abstraction",
            "--certificate",
        ])
        .arg(&candidate)
        .env("VIGIL_CODEX_BIN", "/nonexistent/codex")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["verdict"], "Proven");
    assert_eq!(report["component"], "abstraction_coverage");
    assert_eq!(report["property_proved"], false);
}

#[test]
fn reset_logic_does_not_imply_an_initialized_source_state() {
    let case = case();
    let source = common::rtl("");
    let loaded = common::lower(
        &case.request,
        common::lfsr_model(),
        "model.sva",
        Some(&source),
    )
    .unwrap();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let report = vigil::verification::verify(
        &loaded.design.design,
        &loaded.graph,
        InitialState::Auto,
        &["clk_i".into()],
        Default::default(),
        &solver,
    )
    .unwrap();
    assert_eq!(report.verdict, vigil::verification::Verdict::CoverageFailed);
    assert!(report.initialization.unwrap().premise.is_none());
}

#[test]
fn symbolic_case_policy_preserves_source_initialization_and_does_not_fix_unknown_storage_to_zero() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("design.sv"),
        r#"module dut(input logic clk);
        logic [3:0] q;
        logic [3:0] declared = 3, explicit_unknown = 'x, assigned;
        initial begin
            assigned = 5;
            assume (q[0] === 1'b0);
        end
        Goal: assert property (@(posedge clk) s_eventually q[0] === 1'b0);
        endmodule"#,
    )
    .unwrap();
    let certificate = r#"(* vig_target="Goal" *) module Certificate;
        (* vig_node, vig_initial *) property Expected;
            !$isunknown(q) && q[0] === 1'b0 && declared === 4'd3 &&
            assigned === 4'd5 && explicit_unknown === 4'bxxxx;
        endproperty
        (* vig_edge, vig_from="Expected", vig_to="Expected", vig_transitions="T0" *)
        property Step; 1'b1; endproperty
        endmodule"#;
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let mut config = json!({"version":1,"design":{"top":"dut","files":["design.sv"]}, "verify":{"targets":["Goal"]},"clock":[{"signal":"clk"}]});
    config["initialization"] = json!({"kind":"symbolic"});
    let path = dir.path().join("vigil.toml");
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    let case = Case::read(&path).unwrap();
    let problem = case.task("Goal".into()).unwrap();
    let report = vigil::reporting::coverage(&problem.check_coverage(certificate, &solver).unwrap());
    assert_eq!(report["verdict"], "Proven", "{report}");
    assert_eq!(report["conditional_on"]["initial_boundary"], "Symbolic");
    assert_eq!(
        report["conditional_on"]["initialization"]["uninitialized"],
        "SymbolicBits"
    );
    let zero_only = certificate.replace("!$isunknown(q)", "q === 4'd0");
    assert_eq!(
        vigil::reporting::coverage(&problem.check_coverage(&zero_only, &solver).unwrap())["verdict"],
        "CoverageFailed"
    );
    // A symbolic policy cannot silently accept reset settings or certificate premises.
    config["initialization"] = json!({"kind":"symbolic", "signal":"q"});
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    assert!(Case::read(&path).is_err());
}

#[test]
fn pwm_symbolic_startup_is_used_by_the_case_cli_certificate_checker() {
    let dir = tempfile::tempdir().unwrap();
    let candidate = dir.path().join("candidate.sva");
    std::fs::write(
        &candidate,
        r#"(* vig_target="liveness_a" *) module Certificate;
        (* vig_node, vig_initial *) property Known; !$isunknown(cnt_R); endproperty
        (* vig_edge, vig_from="Known", vig_to="Known", vig_transitions="T0" *)
        property Step; 1'b1; endproperty
        (* vig_rank, vig_region="Known" *)
        property Remaining;
            (pulse_red === 1'b0) ? 64'd0 :
                64'({CBITS{1'b1}}) - 64'(cnt_R) + 64'd1;
        endproperty
        endmodule"#,
    )
    .unwrap();
    for number in 1..=12 {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "benchmark/Liveness/cases/LIV-{number:06}/vigil.toml"
        ));
        let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
            .arg("--case")
            .arg(path)
            .arg("--verify-abstraction")
            .arg("--certificate")
            .arg(&candidate)
            .env("VIGIL_CODEX_BIN", "/nonexistent/codex")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{number}: {} {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["verdict"], "Proven");
        assert_eq!(report["conditional_on"]["initial_boundary"], "Symbolic");
        assert_eq!(
            report["conditional_on"]["initialization"]["uninitialized"],
            "SymbolicBits"
        );
    }
}

#[test]
fn qualified_assertion_targets_bind_only_the_selected_instance() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("dut.sv"),
        r#"module leaf(input bit clk); if (1) begin : gen_check
        Done_A: assert property (@(posedge clk) s_eventually clk); end endmodule
        module top(input bit clk); leaf u1(clk),u2(clk); endmodule"#,
    )
    .unwrap();
    let path = dir.path().join("vigil.toml");
    std::fs::write(
        &path,
        r#"version = 1
design = { top = "top", files = ["dut.sv"] }
verify = { targets = ["top.u1.Done_A", "top.u2.gen_check.Done_A"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    let case = Case::read(&path).unwrap();
    let rtl = vigil::frontend::lower(&case.request).unwrap();
    assert!(vigil::case::resolve_assert_target(&rtl.design, "Done_A").is_err());
    for (spec, instance) in case
        .targets
        .select(&rtl.design)
        .unwrap()
        .iter()
        .zip(["u1", "u2"])
    {
        let task = case.task(spec.clone()).unwrap();
        let proof = format!(
            r#"(* vig_scope="top.{instance}",vig_target="{spec}" *) module P;
            (* vig_node,vig_initial *) property N; 1'b1; endproperty
            (* vig_edge,vig_from="N",vig_to="N" *) property Loop; 1'b1; endproperty endmodule"#
        );
        let model = task.lower(&proof).unwrap();
        assert_eq!(
            model.design.design.scope(model.graph.scope()).name,
            instance
        );
    }
}
