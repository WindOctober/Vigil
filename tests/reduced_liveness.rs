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
    let report: Value = serde_json::from_slice(&run.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&run.stderr)));
    if report["property_refuted"] == true {
        assert_eq!(run.status.code(), Some(3));
        assert_eq!(report["property_proved"], false);
    }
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

#[test]
fn delay_lasso_replays_a_sampled_four_state_loop_but_not_after_seeded_startup() {
    let graph = include_str!("../examples/witnesses/delay-061.sva");
    let reduction = include_str!("../examples/reductions/delay.json");
    let (_, report) = replay("000061", reduction, graph);
    assert_eq!(report["property_refuted"], true, "{report}");
    assert_eq!(report["property_proved"], false);
    let frames = report["rtl"]["obligations"][0]["frames"]
        .as_array()
        .unwrap();
    assert_eq!(frames.iter().filter(|row| row["sample"] == true).count(), 1);
    assert!(
        frames.iter().all(|row| row["signals"]["DELAY.rst"] == "0"
            && row["signals"]["DELAY.cnt"] == "xxxxxxxxxxxxx")
    );
    let (_, report) = replay("000053", reduction, graph);
    assert_eq!(report["property_refuted"], false, "{report}");
    assert_eq!(report["rtl"]["obligations"][0]["status"], "Unsat");

    // Same benchmark and reduction, without relying on an identical final state
    // or specifying the phase in which the recurrent region is entered.
    let region = r#"(* vig_scope="DELAY", vig_target="liveness_a", vig_clause="clause-001",
       vig_prefix="Stay", vig_cycle="Stay,Stay,Stay,Stay", vig_recurrent="Trap" *) module Proof;
    (* vig_node, vig_initial *) property Trap; (cnt === 'x) && !rst; endproperty
    (* vig_edge,vig_from="Trap",vig_to="Trap" *) property Stay; !rst; endproperty endmodule"#;
    let (_, report) = replay("000061", reduction, region);
    assert_eq!(report["property_refuted"], true, "{report}");
    assert_eq!(report["rtl"]["obligations"][0]["kind"], "recurrent_region");
    let (_, seeded) = replay("000053", reduction, region);
    assert_eq!(
        seeded["rtl"]["obligations"][0]["checks"][0]["status"],
        "Unsat"
    );
}

#[test]
fn lasso_must_close_real_storage_and_history_and_satisfy_fairness_on_its_cycle() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("case.json");
    fs::write(
        &case,
        r#"{"suite":"test","clocks":["clk"],"top":"dut","files":["dut.sv"],"targets":["Goal"]}"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal" *) module Proof;
    (* vig_node,vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge,vig_from="Any",vig_to="Any" *) property Step; 1'b1; endproperty endmodule"#;
    let run = |prefix: usize, cycle: usize, reduction: &str| {
        let prefix = if prefix == 0 {
            String::new()
        } else {
            format!(", vig_prefix=\"{}\"", vec!["Step"; prefix].join(","))
        };
        let cycle = vec!["Step"; cycle].join(",");
        replay_file(
            &case,
            reduction,
            &format!("(* vig_clause=\"clause-001\", vig_cycle=\"{cycle}\"{prefix} *)\n{graph}"),
        )
        .1
    };
    fs::write(dir.path().join("dut.sv"),"module dut(input bit clk,a); bit toggle=0; always @(posedge clk) toggle <= !toggle; Goal: assert property (@(posedge clk) s_eventually (toggle && a)); endmodule").unwrap();
    let gf = r#"{"target":"G F ap0","assumptions":"True"}"#;
    assert_eq!(run(0, 4, gf)["property_refuted"], false);
    assert_eq!(run(0, 8, gf)["property_refuted"], true);
    fs::write(dir.path().join("dut.sv"),"module dut(input bit clk,a); Goal: assert property (@(posedge clk) s_eventually a); endmodule").unwrap();
    let delayed = r#"{"histories":[{"name":"prev","initial":true,"update":"ap0"}],"target":"G F prev","assumptions":"True"}"#;
    assert_eq!(run(0, 4, delayed)["property_refuted"], false);
    assert_eq!(run(4, 4, delayed)["property_refuted"], true);
    fs::write(dir.path().join("dut.sv"),"module dut(input bit clk,a); Env: assume property (@(posedge clk) s_eventually a); Goal: assert property (@(posedge clk) s_eventually a); endmodule").unwrap();
    assert_eq!(
        run(4, 4, r#"{"target":"G F ap0","assumptions":"G F ap1"}"#)["property_refuted"],
        false
    );
    let region = format!(
        "(* vig_clause=\"clause-001\", vig_cycle=\"Step,Step,Step,Step\", vig_recurrent=\"Any\" *)\n{graph}"
    );
    let fair = replay_file(
        &case,
        r#"{"target":"G F ap0","assumptions":"G F ap1"}"#,
        &region,
    )
    .1;
    assert_eq!(
        fair["rtl"]["obligations"][0]["checks"][1]["status"], "Sat",
        "{fair}"
    );
}

#[test]
fn region_can_ignore_a_free_running_counter_but_not_a_possible_timeout() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("case.json");
    fs::write(
        &case,
        r#"{"suite":"test","clocks":["clk"],"top":"dut","files":["dut.sv"],"targets":["Goal"]}"#,
    )
    .unwrap();
    let dut = "module dut(input bit clk, pick); bit armed=0; bit [7:0] cnt=0;
        always @(posedge clk) begin cnt<=cnt+1'b1; if(pick) armed<=1; end
        Goal: assert property (@(posedge clk) s_eventually (armed && (&cnt))); endmodule";
    fs::write(dir.path().join("dut.sv"), dut).unwrap();
    let run = |invariant: Option<&str>, predicate: &str| {
        let recurrent = invariant
            .map(|inv| format!(", vig_recurrent=\"{inv}\""))
            .unwrap_or_default();
        let proof=format!("(* vig_clause=\"clause-001\", vig_cycle=\"Step,Step,Step,Step\"{recurrent}, vig_target=\"Goal\" *) module Proof;
            (* vig_node, vig_initial *) property Any; 1'b1; endproperty
            (* vig_node *) property Trap; {predicate}; endproperty
            (* vig_edge,vig_from=\"Any\",vig_to=\"Any\" *) property Step; 1'b1; endproperty endmodule");
        replay_file(
            &case,
            r#"{"target":"G F ap0","assumptions":"True"}"#,
            &proof,
        )
        .1
    };
    assert_eq!(run(None, "!armed && !pick")["property_refuted"], false);
    let region = run(Some("Trap"), "!armed && !pick");
    assert_eq!(region["property_refuted"], true, "{region}");
    let unreachable = run(Some("Trap"), "armed");
    assert_eq!(
        unreachable["rtl"]["obligations"][0]["checks"][0]["status"],
        "Unsat"
    );
    // One round easily succeeds from cnt=0, but not from every entry:
    // a counter overflow forces the target regardless of the chosen inputs.
    fs::write(
        dir.path().join("dut.sv"),
        dut.replace("armed && (&cnt)", "(&cnt)"),
    )
    .unwrap();
    let timeout = run(Some("Trap"), "!armed && !pick");
    assert_eq!(
        timeout["rtl"]["obligations"][0]["checks"][1]["status"], "Sat",
        "{timeout}"
    );
    assert_eq!(timeout["property_refuted"], false);
}

#[test]
fn a_stopped_target_clock_or_an_ignored_clock_progress_premise_cannot_refute() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("case.json");
    fs::write(dir.path().join("dut.sv"),"module dut(input bit clk, other, a); Goal: assert property (@(posedge clk) s_eventually a); endmodule").unwrap();
    let graph = r#"(* vig_target="Goal", vig_clause="clause-001", vig_cycle="Stay,Stay,Stay,Stay" *) module Proof;
    (* vig_node,vig_initial *) property Any; !other; endproperty
    (* vig_edge,vig_from="Any",vig_to="Any" *) property Stay; !a; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let run = |progress: bool, g: &str| {
        fs::write(&case,json!({"suite":"test","clocks":["clk",{"signal":"other","progress":progress}],"top":"dut","files":["dut.sv"],"targets":["Goal"]}).to_string()).unwrap();
        replay_file(&case, reduction, g).1
    };
    assert_eq!(run(false, graph)["property_refuted"], true);
    assert_eq!(run(true, graph)["property_refuted"], false);
    assert_eq!(
        run(false, &graph.replace("!other;", "!clk;"))["property_refuted"],
        false
    );
}
