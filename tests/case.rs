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
        &solver,
    )
    .unwrap();
    assert_eq!(report.verdict, vigil::verification::Verdict::CoverageFailed);
    assert!(report.initialization.unwrap().premise.is_none());
}
