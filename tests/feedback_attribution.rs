//! Public replay diagnostics: local counterexamples, not reachable traces.
use serde_json::{Value, json};
use std::{fs, process::Command};

const LOOP: &str = r#"(* vig_node,vig_initial *) property All; 1'b1; endproperty
(* vig_edge,vig_from="All",vig_to="All" *) property Stay; 1'b1; endproperty"#;
const FIELDS: &str = r#"typedef struct packed {logic valid; logic gnt;} slot_t;
slot_t s; slot_t arr[2]; assign s.gnt=1'bx; assign arr[0].valid=1'b0;"#;
fn replay(rtl: &str, graph: &str, reduction: Value) -> Value {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("vigil.toml"),
        r#"version = 1
suite = "test"
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    fs::write(dir.join("dut.sv"),format!("module dut(input bit clk); {rtl}\nGoal: assert property (@(posedge clk) s_eventually done); endmodule")).unwrap();
    fs::write(
        dir.join("proof.sva"),
        format!("(* vig_target=\"Goal\" *) module P; {graph} endmodule"),
    )
    .unwrap();
    fs::write(dir.join("reduction.json"), reduction.to_string()).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .current_dir(dir)
        .args([
            "--case",
            "vigil.toml",
            "--check-reduction",
            "reduction.json",
            "--check-proof",
            "proof.sva",
        ])
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&output.stderr)));
    assert_eq!(report["property_proved"], false, "{report}");
    report["rtl"].clone()
}
fn simple() -> Value {
    json!({"target":"G F ap0","assumptions":"True"})
}

#[test]
fn coverage_culprit_survives_wide_witness_compaction() {
    let extras = (0..23)
        .map(|i| format!("bit r{i}=0; always_ff @(posedge clk) r{i}<=!r{i};"))
        .collect::<String>();
    let report = replay(
        &format!("bit done; {extras} logic culprit; always_ff @(posedge clk) culprit<=1'bx;"),
        &format!(
            "{} (* vig_node *) property EmptyA; 1'b0; endproperty (* vig_node *) property EmptyB; 1'b0; endproperty",
            LOOP.replace("Stay; 1'b1", "Stay; !$isunknown(culprit) && (r22 || !r22)")
        ),
        simple(),
    );
    assert_eq!(report["coverage"], "CoverageFailed", "{report}");
    let c = report["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["check"] == "All successor coverage")
        .unwrap();
    let checks = report["obligations"].as_array().unwrap();
    assert!(checks.len() > 4);
    assert!(checks.iter().any(|c| c["check"] == "initial coverage"));
    assert!(
        checks
            .iter()
            .filter(|c| c["outcome"] != "counterexample")
            .all(|c| c.get("rtl_signals").is_none())
    );
    let signals = c["rtl_signals"].as_object().unwrap();
    assert_eq!(signals.len(), 16);
    assert!(signals.contains_key("dut.r22"));
    let pre = &signals["dut.culprit"];
    assert!(
        matches!(pre.as_str().or_else(|| pre[0].as_str()), Some("x" | "z")),
        "{c}"
    );
    assert!(
        c["unknown_signals"]
            .as_array()
            .unwrap()
            .contains(&json!("dut.culprit"))
    );
    assert!(c["omitted_signals"].as_u64().unwrap() > 0);
}

#[test]
fn lemma_initial_and_preservation_reveal_fields_in_the_predicate_model() {
    let rtl = format!("bit done=0; always_ff @(posedge clk) done<=1; {FIELDS}");
    for (predicate, kind) in [
        ("s.gnt || arr[0].valid", "initial"),
        ("!done || s.gnt || arr[0].valid", "preservation"),
    ] {
        let graph = format!("{LOOP} (* vig_lemma *) property Safe; {predicate}; endproperty");
        let report = replay(&rtl, &graph, simple());
        let c = report["obligations"].as_array().unwrap().last().unwrap();
        assert_eq!(c["check"], format!("lemma Safe: {kind}"), "{report}");
        assert_eq!(c["rtl_signals"]["dut.s.gnt"], "x", "{c}");
        assert_eq!(c["rtl_signals"]["dut.arr[0].valid"], "0");
        assert_eq!(c["unknown_signals"], json!(["dut.s.gnt"]));
        assert_eq!(c["proof_observations"][0]["alias"], "Safe");
        if kind == "preservation" {
            assert_eq!(c["rtl_signals"]["dut.done"], json!(["0", "1"]));
            assert_eq!(c["proof_observations"][1]["value"], "x");
        }
    }
}

#[test]
fn scalar_and_tuple_unknown_ranks_report_one_event_independent_failure() {
    let assumptions = (1..=10)
        .map(|i| {
            format!("bit fair{i}; A{i}: assume property (@(posedge clk) s_eventually fair{i});")
        })
        .collect::<String>();
    let fair = (1..=10)
        .map(|i| format!("(G F ap{i})"))
        .collect::<Vec<_>>()
        .join(" & ");
    let histories = (0..12)
        .map(|i| json!({"name":format!("unused{i}"),"initial":false,"update":"ap0"}))
        .collect::<Vec<_>>();
    let aliases = (0..12)
        .map(|i| format!("(* vig_observe=\"history\",vig_of=\"unused{i}\" *) bit prev{i};"))
        .collect::<String>();
    for part in [
        "",
        r#"(* vig_rank_part,vig_on="R" *) property Lane; arr[0].valid; endproperty"#,
    ] {
        let report = replay(
            &format!("bit done; {FIELDS} {assumptions}"),
            &format!(
                "{LOOP} {aliases} (* vig_rank,vig_region=\"All\" *) property R; {{s.gnt,arr[0].valid}}; endproperty {part}"
            ),
            json!({"assumptions":fair,"target":"G F ap0","histories":histories}),
        );
        let o = &report["obligations"][0];
        let rejected = o["local_steps_reachability_unchecked"]
            .as_array()
            .unwrap_or_else(|| panic!("{report}"));
        assert_eq!(rejected.len(), 1);
        assert!(o.get("attempts").is_none());
        let entry = &rejected[0];
        assert_eq!(entry["obligation"], "rank_nonincreasing");
        assert!(entry.get("event").is_none());
        let step = &entry["step"];
        assert_eq!(step["rank_pre"], "x0", "{step}");
        assert_eq!(step["rtl_signals"]["dut.s.gnt"], "x");
        assert_eq!(step["rtl_signals"]["dut.arr[0].valid"], "0");
        assert!(
            step["unknown_signals"]
                .as_array()
                .unwrap()
                .contains(&json!("dut.s.gnt"))
        );
        assert_eq!(step["rank_components"].is_array(), !part.is_empty());
        assert_eq!(step["strict"], false);
        assert_eq!(step["values"].as_object().unwrap().len(), 1);
        assert!(step["values"]["ap0"].is_boolean());
    }
}

#[test]
fn inactive_activation_reports_packed_projections() {
    let graph = format!(
        r#"{LOOP} (* vig_rank,vig_region="All" *) property R; 1'b0; endproperty
    (* vig_activation,vig_on="R" *) property Act; s.gnt || arr[0].valid; endproperty"#
    );
    let report = replay(&format!("bit done; {FIELDS}"), &graph, simple());
    let a = &report["obligations"][0]["activations"][0];
    assert_eq!(a["obligation"], "activation_recurrence", "{report}");
    let sample = &a["inactive_components"][0]["sampled_step_reachability_unchecked"];
    assert_eq!(sample["values"]["dut.s.gnt"], "x", "{sample}");
    assert_eq!(sample["values"]["dut.arr[0].valid"], "0");
    assert!(
        sample["unknown_signals"]
            .as_array()
            .unwrap()
            .contains(&json!("dut.s.gnt"))
    );
}

#[test]
fn two_inactive_siblings_each_get_a_sample() {
    let graph = r#"(* vig_node,vig_initial *) property A; !phase; endproperty
    (* vig_node *) property B; phase; endproperty
    (* vig_edge,vig_from="A",vig_to="A" *) property AA; 1'b1; endproperty
    (* vig_edge,vig_from="B",vig_to="B" *) property BB; 1'b1; endproperty
    (* vig_edge,vig_from="A",vig_to="B" *) property AB; 1'b1; endproperty
    (* vig_edge,vig_from="B",vig_to="A" *) property BA; 1'b1; endproperty
    (* vig_rank,vig_region="A,B" *) property R; fuel; endproperty
    (* vig_activation,vig_on="R" *) property Advance; fuel!=0; endproperty"#;
    let rtl = "bit done, phase=0; bit [2:0] fuel=7; always_ff @(posedge clk) if(fuel!=0) begin phase<=!phase; fuel<=fuel-1'b1; end";
    let report = replay(rtl, graph, simple());
    let parts = report["obligations"][0]["activations"][0]["inactive_components"]
        .as_array()
        .unwrap();
    assert_eq!(parts.len(), 2, "{report}");
    for p in parts {
        assert_eq!(
            p["sampled_step_reachability_unchecked"]["values"]["dut.fuel"], "000",
            "{p}"
        );
    }
}

#[test]
fn large_product_keeps_the_trigger_history_without_its_unrelated_neighbors() {
    let histories = (0..10)
        .map(|i| json!({"name":format!("delay{i}"),"initial":false,"update":"ap1"}))
        .collect::<Vec<_>>();
    let aliases = (0..10)
        .map(|i| format!("(* vig_observe=\"history\",vig_of=\"delay{i}\" *) bit prev{i};"))
        .collect::<String>();
    let report = replay(
        "bit done, fair; A: assume property (@(posedge clk) s_eventually fair);",
        &format!(
            "{aliases} {LOOP} (* vig_rank,vig_region=\"All\" *) property R; 1'b0; endproperty"
        ),
        json!({"target":"G F ap0","assumptions":"G F delay9","histories":histories}),
    );
    let values =
        &report["obligations"][0]["local_steps_reachability_unchecked"][0]["step"]["values"];
    assert_eq!(values["history.delay9.pre"], true, "{report}");
    assert!(values["history.delay9.post"].is_boolean());
    assert_eq!(values.as_object().unwrap().len(), 2);
}

#[test]
fn lemma_separates_history_aliases_from_dynamic_lane_probes() {
    let graph = format!(
        r#"{LOOP}
    (* vig_observe="history", vig_of="past_done" *) bit prev;
    (* vig_lemma *) property Safe; prev || arr[idx].valid; endproperty"#
    );
    let report = replay(
        &format!("{FIELDS} bit done,idx=0;"),
        &graph,
        json!({"target":"G F ap0","assumptions":"True","histories":[{"name":"past_done","initial":false,"update":"ap0"}]}),
    );
    let c = report["obligations"].as_array().unwrap().last().unwrap();
    let rtl = c["rtl_signals"].as_object().unwrap();
    assert_eq!(rtl["dut.idx"], "0", "{c}");
    assert!(
        rtl.iter()
            .any(|(n, v)| n.starts_with("dut.arr[") && n.ends_with("].valid") && v == "0")
    );
    assert_eq!(rtl.len(), 2);
    assert!(
        c["proof_observations"]
            .as_array()
            .unwrap()
            .contains(&json!({"alias":"prev","frame":"pre","value":"0"}))
    );
}

const MISMATCH_RANK: &str = r#"(* vig_rank,vig_region="All" *) property R; 1'b0; endproperty
    (* vig_activation,vig_on="R" *) property AtMismatch; a && !b; endproperty"#;

#[test]
fn predecessor_is_global_not_a_reachable_trace_or_a_bad_suffix_step() {
    // In the first design a rising edge reaches 10 from 00. In the second,
    // every rising edge writes equal bits, but a non-edge scheduler step can
    // hold 10. Neither permits labeling the projection unreachable_1step.
    for next_b in ["1'b0", "1'b1"] {
        let rtl = format!(
            "bit a=0, b=0; always_ff @(posedge clk) begin a<=1; b<={next_b}; end wire done=!(a && !b);"
        );
        let r = replay(&rtl, &format!("{LOOP} {MISMATCH_RANK}"), simple());
        let a = &r["obligations"][0]["activations"][0];
        assert_eq!(a["obligation"], "rank_order", "{r}");
        let step = &a["local_step_reachability_unchecked"];
        assert_eq!(step["reachability"], "has_1step_predecessor", "{r}");
        assert!(step.get("unreachable_cube").is_none());
        assert!(step.get("known_at_initial").is_none());
    }
}

#[test]
fn known_at_initial_distinguishes_reset_from_uninitialized_in_one_focal_step() {
    let graph = format!(
        r#"{LOOP}
        (* vig_rank,vig_region="All" *) property R; 1'b0; endproperty
        (* vig_activation,vig_on="R" *) property Act; rst_reg === 1'bz && uninit_reg === 1'bx; endproperty
        (* vig_rank,vig_region="All" *) property S; 1'b0; endproperty
        (* vig_activation,vig_on="S" *) property Again; rst_reg === 1'bz && uninit_reg === 1'bx; endproperty"#
    );
    let r = replay(
        "bit done; logic rst_reg=0, uninit_reg; always_ff @(posedge clk) begin rst_reg<=1'bz; uninit_reg<=1'bx; end",
        &graph,
        simple(),
    );
    let acts = r["obligations"][0]["activations"].as_array().unwrap();
    assert_eq!(acts.len(), 2, "{r}");
    let first = &acts[0]["local_step_reachability_unchecked"];
    assert_eq!(first["rtl_signals"]["dut.rst_reg"], "z");
    assert_eq!(first["rtl_signals"]["dut.uninit_reg"], "x");
    assert_eq!(first["known_at_initial"], json!(["dut.rst_reg"]), "{r}");
    assert_eq!(first["reachability"], "has_1step_predecessor");
    let second = &acts[1]["local_step_reachability_unchecked"];
    assert!(second["unknown_signals"].is_array());
    assert!(second.get("known_at_initial").is_none() && second.get("reachability").is_none());
}

#[test]
fn lemma_and_successor_checks_use_pre_values_from_the_failure() {
    let rtl = "bit done, a=0, b=0; always_ff @(posedge clk) begin a<=1; b<=a; end";
    let r = replay(
        rtl,
        &format!("{LOOP} (* vig_lemma *) property Safe; !b && (a || !a); endproperty"),
        simple(),
    );
    let lemma = r["obligations"].as_array().unwrap().last().unwrap();
    assert_eq!(lemma["check"], "lemma Safe: preservation", "{r}");
    assert_eq!(lemma["reachability"], "has_1step_predecessor");
    let r = replay(
        rtl,
        &LOOP.replace("Stay; 1'b1", "Stay; !(a && !b)"),
        simple(),
    );
    let c = r["obligations"].as_array().unwrap().last().unwrap();
    assert_eq!(c["check"], "All successor coverage", "{r}");
    assert_eq!(c["reachability"], "has_1step_predecessor");
    for step in [lemma, c] {
        assert!(step.get("unreachable_cube").is_none());
    }
}

fn cancel_reduction() -> Value {
    json!({"target":"G F ap0", "assumptions":"G F (!waiting | cancel0_since | ap0)",
        "histories":[{"name":"waiting","initial":false,"update":"!ap0 & (!cancel0_now | (waiting & !cancel0_since))"}]})
}

fn assert_low_lane_cube(step: &Value) {
    assert_eq!(step["reachability"], "unreachable_1step", "{step}");
    let cube = step["unreachable_cube"].as_object().unwrap();
    assert_eq!(cube.len(), 2, "{step}");
    assert!(
        cube.iter()
            .any(|(n, v)| n.starts_with("dut.a[") && v == "1")
    );
    assert!(
        cube.iter()
            .any(|(n, v)| (n == "dut.b" || n == "dut.clk") && v == "0")
    );
}

#[test]
fn rank_order_minimizes_a_genuinely_unreachable_product_projection() {
    // Unlike a posedge-only flop, cancellation history is updated even on
    // non-edges. At a low post boundary `!clk` has set `seen`, so a[seen]
    // is zero. At startup both lanes of a are zero. Neither fact alone
    // excludes a high selected lane at an arbitrary local *source*.
    let mut rtl = "bit done, armed=0; always_ff @(posedge clk) armed<=1; wire [1:0] a={1'b0,armed}; wire b=clk; Fair: assume property (@(posedge clk) disable iff (!clk) s_eventually done);".to_owned();
    let mut activation = "a[seen] && !b".to_owned();
    for i in 0..6 {
        rtl += &format!(" bit [3:0] d{i}=0; always_ff @(posedge clk) d{i}<=d{i}+1'b1;");
        activation += &format!(" && d{i}==d{i}");
    }
    let graph = format!(
        r#"{LOOP}
        (* vig_observe="cancel_history",vig_of="cancel0_since" *) bit seen;
        (* vig_rank,vig_region="All" *) property R; 1'b0; endproperty
        (* vig_activation,vig_on="R" *) property AtMismatch; {activation}; endproperty"#
    );
    let reduction = cancel_reduction();
    let r = replay(&rtl, &graph, reduction);
    let step = &r["obligations"][0]["activations"][0]["local_step_reachability_unchecked"];
    assert_low_lane_cube(step);
    assert!(
        step["rtl_signals"]
            .as_object()
            .unwrap()
            .contains_key("dut.d5")
    );
}

#[test]
fn preservation_minimizes_the_unreachable_source_not_the_violating_post() {
    // `missed` remembers a sample whose incoming cancellation pulse was
    // absent. A post violation is possible locally, but only from an armed
    // low-clock state where the cancellation accumulator is still clear.
    let rtl = "bit done, armed=0; always_ff @(posedge clk) armed<=1; wire [1:0] a={1'b0,armed}; wire b=clk; Fair: assume property (@(posedge clk) disable iff (!clk) s_eventually done); Arm: assume property (@(posedge clk) s_eventually armed);";
    let reduction = json!({"target":"G F ap0", "assumptions":"(G F (!waiting | cancel0_since | ap0)) & (G F ap1)", "histories":[{"name":"waiting","initial":false,"update":"!ap0 & (!cancel0_now | (waiting & !cancel0_since))"}, {"name":"missed","initial":false,"update":"ap1 & !cancel0_since"}]});
    let graph = format!(
        r#"{LOOP}
        (* vig_observe="cancel_history",vig_of="cancel0_since" *) bit seen;
        (* vig_observe="history",vig_of="missed" *) bit missed_pulse;
        (* vig_lemma *) property Safe; !missed_pulse && (a[seen] || !a[seen]) && (b || !b); endproperty"#
    );
    let r = replay(rtl, &graph, reduction);
    let c = r["obligations"].as_array().unwrap().last().unwrap();
    assert_eq!(c["check"], "lemma Safe: preservation", "{r}");
    assert_low_lane_cube(c);
}

#[test]
fn a_predecessor_may_violate_the_failed_lemma() {
    // With disable held high, an armed state with a clear accumulator must
    // have come from a posedge with armed already set: a low-clock source
    // where Safe is false. Assuming Safe(pre) in the diagnostic loses it.
    let rtl = "bit done, armed=0; always_ff @(posedge clk) armed<=armed; wire [1:0] a={1'b0,armed}; wire kill=1; Fair: assume property (@(posedge clk) disable iff (kill) s_eventually done);";
    let reduction = cancel_reduction();
    let graph = format!(
        r#"{LOOP}
        (* vig_observe="cancel_history",vig_of="cancel0_since" *) bit seen;
        (* vig_lemma *) property Safe; !armed || (clk && a[seen]); endproperty"#
    );
    let r = replay(rtl, &graph, reduction);
    let c = r["obligations"].as_array().unwrap().last().unwrap();
    assert_eq!(c["check"], "lemma Safe: preservation", "{r}");
    assert_eq!(c["reachability"], "has_1step_predecessor", "{r}");
    assert!(c.get("unreachable_cube").is_none());
}

#[test]
fn successor_gets_one_focal_slot_even_with_initial_and_sibling_failures() {
    let graph = r#"(* vig_node,vig_initial *) property One; armed; endproperty
        (* vig_node *) property Another; armed; endproperty"#;
    let r = replay(
        "bit done, armed=0; logic data=0; always_ff @(posedge clk) begin armed<=1; data<=1'bx; end",
        graph,
        simple(),
    );
    let checks = r["obligations"].as_array().unwrap();
    for (name, expected) in [
        ("initial coverage", false),
        ("One successor coverage", true),
        ("Another successor coverage", false),
    ] {
        let c = checks.iter().find(|c| c["check"] == name).unwrap();
        assert_eq!(c["outcome"], "counterexample", "{r}");
        assert_eq!(c.get("reachability").is_some(), expected, "{r}");
        if expected {
            assert_eq!(c["reachability"], "has_1step_predecessor");
        }
    }
}

#[test]
fn a_rank_predecessor_may_be_outside_the_bad_suffix() {
    // The failed rank increases on a non-sample step. Its source is armed
    // with `seen` clear, which only a sample can produce. All such samples satisfy
    // done, so *none* of these predecessors lies on the FG(!done) suffix.
    let rtl = "bit armed=0; wire done=armed, kill=1; always_ff @(posedge clk) armed<=armed; wire [1:0] a={1'b0,armed}; Fair: assume property (@(posedge clk) disable iff (kill) s_eventually done);";
    let graph = format!(
        r#"{LOOP}
        (* vig_observe="cancel_history",vig_of="cancel0_since" *) bit seen;
        (* vig_rank,vig_region="All" *) property R; !(clk && a[seen]); endproperty
        (* vig_activation,vig_on="R" *) property Never; 1'b0; endproperty"#
    );
    let r = replay(rtl, &graph, cancel_reduction());
    let step = &r["obligations"][0]["activations"][0]["local_step_reachability_unchecked"];
    assert_eq!(step["reachability"], "has_1step_predecessor", "{r}");
    assert!(step.get("unreachable_cube").is_none());
}

#[test]
fn a_post_only_x_is_attributed_even_when_the_source_matches_startup() {
    let r = replay(
        "bit done; logic rst_reg=0; always_ff @(posedge clk) rst_reg<=1'bx;",
        &LOOP.replace("All; 1'b1", "All; rst_reg === 1'b0"),
        simple(),
    );
    let c = r["obligations"].as_array().unwrap().last().unwrap();
    assert_eq!(c["check"], "All successor coverage", "{r}");
    assert_eq!(c["rtl_signals"]["dut.rst_reg"], json!(["0", "x"]));
    assert_eq!(c["known_at_initial"], json!(["dut.rst_reg"]));
    assert!(c.get("unreachable_cube").is_none() && c.get("reachability").is_none());
}
