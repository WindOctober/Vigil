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
        "/benchmark/Liveness/cases/LIV-000422/case.json"
    )))
    .unwrap()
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
        "top": "dut", "files": ["design.sv"], "targets": ["Recurrence"], "clocks": ["clk"],
        "include_dirs": ["include"], "defines": ["ENABLE_TARGET"],
        "parameters": {"WIDTH": 3}
    });
    let path = directory.join("case.json");
    std::fs::write(&path, config.to_string()).unwrap();
    let case = Case::read(&path).unwrap();
    let design = vigil::frontend::lower(&case.request).unwrap();
    assert_eq!(case.targets.select(&design.design).unwrap(), ["Recurrence"]);
    assert_eq!(
        case.initialization.resolve(&design.design).unwrap(),
        InitialState::Auto
    );
    let original = config.clone();
    for clocks in [json!([]), json!(["clk", "clk"]), json!([""]), json!("clk")] {
        config["clocks"] = clocks;
        std::fs::write(&path, config.to_string()).unwrap();
        assert!(Case::read(&path).is_err());
    }
    config = original.clone();
    config.as_object_mut().unwrap().remove("clocks");
    std::fs::write(&path, config.to_string()).unwrap();
    assert!(
        Case::read(&path)
            .err()
            .unwrap()
            .contains("missing field `clocks`")
    );
    config = original.clone();
    config["unsupported_requirements"] = json!(["The upstream reset sequence is not represented"]);
    std::fs::write(&path, config.to_string()).unwrap();
    assert!(
        Case::read(&path)
            .err()
            .unwrap()
            .contains("upstream reset sequence")
    );
    config = original.clone();
    config["clocking"] = json!("automatic");
    std::fs::write(&path, config.to_string()).unwrap();
    assert!(Case::read(&path).err().unwrap().contains("unknown field"));
    config = original;
    config["assumptions"] = json!(["q == 0"]);
    std::fs::write(&path, config.to_string()).unwrap();
    assert!(Case::read(&path).err().unwrap().contains("unknown field"));
}

#[test]
fn neuralmc_case_local_assertions_compile_through_the_native_frontend() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("benchmark/Liveness/cases");
    let mut failures = Vec::new();
    for entry in std::fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path().join("case.json");
        if !path.is_file() {
            continue;
        }
        let config: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        if config["suite"] != "neuralmc" {
            continue;
        }
        let case = Case::read(&path).unwrap();
        let compiled = vigil::ffi::compile(&case.request).unwrap();
        if !compiled.ok {
            failures.push(format!("{}: {}", case.id, compiled.diagnostics.join("\n")));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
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
                "/benchmark/Liveness/cases/LIV-000422/case.json"
            ),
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
    let case = case();
    let mut unrestricted = common::rtl("");
    unrestricted.replacements.push((
        "    NoExternalSeed: assume (seed_en_i === 1'b0);".into(),
        "".into(),
    ));
    let loaded = common::lower(
        &case.request,
        common::lfsr_model(),
        "candidate.sva",
        Some(&unrestricted),
    )
    .unwrap();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let checked = vigil::liveness::verify(
        &loaded.design.design,
        &loaded.graph,
        case.initialization.resolve(&loaded.design.design).unwrap(),
        &case.clocks,
        vigil::symbolic::transition::TransitionOptions {
            input_domain: case.input_domain,
            undriven_nets: case.undriven_nets,
        },
        &solver,
    )
    .unwrap();
    assert_ne!(checked.verdict, vigil::liveness::Verdict::Proven);
}

#[test]
fn all_targets_reports_unsupported_properties_instead_of_silently_proving_a_subset() {
    let dir = std::env::temp_dir().join(format!("vigil-all-targets-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let config = json!({
        "schema_version": 1, "case_id": "all-target-test", "top": "task_targets",
        "configuration": {"kind":"source_files", "parameters":{}},
        "frontend": {"profile":"plain", "options":[], "defines":[], "include_dirs":[]},
        "inputs": {"files":[concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/task_targets.sv")]},
        "targets":"all", "clocks":["clk"]
    });
    let config_path = dir.join("case.json");
    std::fs::write(&config_path, config.to_string()).unwrap();
    use std::os::unix::fs::PermissionsExt;
    let fake = dir.join("codex");
    std::fs::write(
        &fake,
        r#"#!/bin/sh
cat > /dev/null
cat > candidate.sva <<'SVA'
(* vig_target="Recurrence_A" *) module Model;
(* vig_node, vig_initial *) property Any; 1'b1; endproperty
(* vig_edge, vig_from="Any", vig_to="Any", vig_transitions="T0" *)
property Step; 1'b1; endproperty
endmodule
SVA
"#,
    )
    .unwrap();
    std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o700)).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(&config_path)
        .args(["--max-checks", "1025"])
        .env("VIGIL_CODEX_BIN", &fake)
        .arg("--output-dir")
        .arg(dir.join("runs"))
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(2),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["all_proven"], false);
    let targets = report["targets"].as_array().unwrap();
    assert!(
        targets
            .iter()
            .any(|t| t["target"] == "Recurrence_A" && t["result"]["verdict"] == "Proven")
    );
    assert!(
        targets
            .iter()
            .any(|t| t["target"] == "Safety_A" && t["result"]["verdict"] == "NotProven")
    );
    let mut forbidden = config;
    forbidden["certificate"] = json!("model.sva");
    std::fs::write(&config_path, forbidden.to_string()).unwrap();
    assert!(
        Case::read(&config_path)
            .err()
            .unwrap()
            .contains("unsupported case field")
    );
    std::fs::remove_dir_all(dir).unwrap();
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
    for mut config in [
        json!({"top":"dut", "files":["design.sv"], "targets":["Goal"], "clocks":["clk"]}),
        json!({
            "schema_version":1, "case_id":"symbolic-initial", "top":"dut",
            "configuration":{"kind":"source_files", "parameters":{}},
            "inputs":{"files":["design.sv"]},
            "frontend":{"profile":"plain", "options":[], "defines":[], "include_dirs":[]},
            "targets":["Goal"], "clocks":["clk"]
        }),
    ] {
        config["initialization"] = json!({"kind":"symbolic"});
        let path = dir.path().join("case.json");
        std::fs::write(&path, config.to_string()).unwrap();
        let case = Case::read(&path).unwrap();
        let design = vigil::frontend::lower(&case.request).unwrap();
        let problem = vigil::verification::task::Task::new(
            case.request,
            "Goal".into(),
            case.initialization.resolve(&design.design).unwrap(),
            case.clocks,
            vigil::symbolic::transition::TransitionOptions {
                input_domain: case.input_domain,
                undriven_nets: case.undriven_nets,
            },
        )
        .unwrap();
        let report = serde_json::to_value(problem.check(certificate, &solver)).unwrap();
        assert_eq!(report["verdict"], "Proven", "{report}");
        assert_eq!(report["conditional_on"]["initial_boundary"], "Symbolic");
        assert_eq!(
            report["conditional_on"]["initialization"]["uninitialized"],
            "SymbolicBits"
        );
        let zero_only = certificate.replace("!$isunknown(q)", "q === 4'd0");
        assert_eq!(
            serde_json::to_value(problem.check(&zero_only, &solver)).unwrap()["verdict"],
            "CoverageFailed"
        );
        // A symbolic policy cannot silently accept reset settings or certificate premises.
        config["initialization"] = json!({"kind":"symbolic", "signal":"q"});
        std::fs::write(&path, config.to_string()).unwrap();
        assert!(Case::read(&path).is_err());
    }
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
            "benchmark/Liveness/cases/LIV-{number:06}/case.json"
        ));
        let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
            .arg("--case")
            .arg(path)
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
