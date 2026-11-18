use serde_json::{Value, json};
use std::{fs, process::Command};

/// Exercise the public replay entry point without relying on an LLM or past run directories.
fn replay(case: &str, reduction: &str, graph: &str) -> (bool, Value) {
    replay_file(
        std::path::Path::new(&format!("benchmark/Liveness/cases/LIV-{case}/case.json")),
        reduction,
        graph,
    )
}

fn replay_file(case: &std::path::Path, reduction: &str, graph: &str) -> (bool, Value) {
    let dir = tempfile::tempdir().unwrap();
    let proposal = dir.path().join("reduction.json");
    let proof = dir.path().join("proof.sva");
    fs::write(&proposal, reduction).unwrap();
    fs::write(&proof, graph).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(case)
        .arg("--check-reduction")
        .arg(proposal)
        .arg("--check-proof")
        .arg(proof)
        .output()
        .unwrap();
    let report = serde_json::from_slice(&run.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&run.stderr)));
    (run.status.success(), report)
}

#[test]
fn temporal_premise_applies_to_the_same_execution_as_the_goal() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("case.json");
    fs::write(
        &case,
        r#"{"suite":"test","clocks":["clk"],"top":"dut","files":["dut.sv"],"targets":["Goal"]}"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal" *) module Proof;
    (* vig_node,vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge,vig_from="Any",vig_to="Any" *) property Stay; 1'b1; endproperty endmodule"#;
    for (input, expected) in [("a", true), ("b", false)] {
        fs::write(dir.path().join("dut.sv"),format!("module dut(input bit clk,a,b); Env: assume property (@(posedge clk) s_eventually {input}); Goal: assert property (@(posedge clk) s_eventually a); endmodule")).unwrap();
        let (ok, report) = replay_file(
            &case,
            r#"{"target":"G F ap0","assumptions":"G F ap1"}"#,
            graph,
        );
        assert_eq!(ok, expected, "{report}");
        assert_eq!(report["rtl"]["coverage"], "Proven");
    }
}

#[test]
fn covered_graph_without_progress_does_not_prove_pwm() {
    let reduction = json!({"target":"G F ap0","assumptions":"True"}).to_string();
    let proof = include_str!("fixtures/reduced/pwm.sva");
    assert!(replay("000001", &reduction, proof).0);
    let (ok, report) = replay(
        "000001",
        &reduction,
        &proof.replace("20'd524288 - {1'b0, cnt_R}", "20'd0"),
    );
    assert!(!ok);
    assert_eq!(report["rtl"]["coverage"], "Proven");
    assert_eq!(report["property_proved"], false);
}

#[test]
fn each_joint_clause_needs_its_own_sufficient_progress_argument() {
    let reduction =
        json!({"target":"G F !ap0 | ((G F ap1) & (G F ap2))","assumptions":"True"}).to_string();
    let proof = include_str!("fixtures/reduced/seven.sva");
    assert!(replay("000154", &reduction, proof).0);
    let (ok, report) = replay(
        "000154",
        &reduction,
        &proof.replace("distance(cnt,digit_select,1'b1)", "16'd0"),
    );
    assert!(!ok);
    assert!(
        report["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["proved_by"].is_string())
    );
}

#[test]
fn delay_history_does_not_override_source_initialization() {
    let (ok, report) = replay(
        "000039",
        include_str!("../examples/reductions/delay.json"),
        include_str!("fixtures/reduced/delay.sva"),
    );
    assert!(!ok);
    assert_eq!(report["check"]["reduction_validated"], true);
    assert_eq!(report["rtl"]["coverage"], "CoverageFailed");
}
