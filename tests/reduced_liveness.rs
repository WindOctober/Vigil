use serde_json::{Value, json};
use std::{fs, process::Command};

const DUT_MANIFEST: &str = r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk" }]
"#;

fn clock_manifest(clocks: Value) -> String {
    toml::to_string(&json!({
        "version": 1,
        "design": {"top": "dut", "files": ["dut.sv"]},
        "verify": {"targets": ["Goal"]},
        "clock": clocks,
    }))
    .unwrap()
}

/// Exercise the public replay entry point without relying on an LLM or past run directories.
fn replay(case: &str, reduction: &str, graph: &str) -> (bool, Value) {
    replay_file(
        std::path::Path::new(&format!("benchmark/Liveness/cases/LIV-{case}/vigil.toml")),
        reduction,
        graph,
    )
}

fn replay_file(case: &std::path::Path, reduction: &str, graph: &str) -> (bool, Value) {
    let run = replay_output(case, reduction, graph);
    let report: Value = serde_json::from_slice(&run.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&run.stderr)));
    if report["property_refuted"] == true {
        assert_eq!(run.status.code(), Some(3));
        assert_eq!(report["property_proved"], false);
    }
    (run.status.success(), report)
}

fn replay_output(case: &std::path::Path, reduction: &str, graph: &str) -> std::process::Output {
    replay_output_with_args(case, reduction, graph, &[])
}

fn replay_output_with_args(
    case: &std::path::Path,
    reduction: &str,
    graph: &str,
    args: &[&str],
) -> std::process::Output {
    let dir = tempfile::tempdir().unwrap();
    let proposal = dir.path().join("reduction.json");
    let proof = dir.path().join("proof.sva");
    fs::write(&proposal, reduction).unwrap();
    fs::write(&proof, graph).unwrap();
    Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(case)
        .arg("--check-reduction")
        .arg(proposal)
        .arg("--check-proof")
        .arg(proof)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn witness_route_observes_the_order_of_each_step() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk);
        bit q=0, r=1; always @(posedge clk) q = r; always @(posedge clk) r = q;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    )
    .unwrap();
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let graph = r#"(* vig_target="Goal", vig_clause="clause-001", vig_prefix="R,R,R,R", vig_cycle="Q,Q,Q,Q" *) module P;
        (* vig_observe="schedule_before", vig_of="dut#0:dut#1" *) bit q_first;
        (* vig_node,vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property Q; q_first; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property R; !q_first; endproperty endmodule"#;
    // Only the first rising edge can choose between 00 and 11. Opposite
    // choices on the cycle remain possible, but cannot change that decision.
    for (prefix, refuted) in [("R,R,R,R", true), ("Q,Q,Q,Q", false)] {
        let (_, report) = replay_file(&case, reduction, &graph.replace("R,R,R,R", prefix));
        assert_eq!(report["property_refuted"], refuted, "{report}");
    }
}

#[test]
fn proof_models_can_read_and_report_registers_in_unnamed_generate_blocks() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module lane #(parameter bit INIT=0)(input bit clk, output wire ready);
             bit q=INIT; always_ff @(posedge clk) q<=q;
             assign ready=q;
           endmodule
           module dut(input bit clk);
             wire [1:0] ready;
             for (genvar k=0; k<2; k++) begin : gen_ports
               if (1) begin
                 lane #(.INIT(k!=0)) u(clk, ready[k]);
               end
             end
             Goal: assert property (@(posedge clk) s_eventually ready[1]);
           endmodule"#,
    );
    let graph = r#"(* vig_target="Goal",vig_using="Fixed" *) module P;
        (* vig_lemma *) property Fixed; !dut.gen_ports[0].genblk1.u.q && dut.gen_ports[1].genblk1.u.q; endproperty
        (* vig_node,vig_initial *) property N; gen_ports[1].genblk1.u.q; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Loop; 1'b1; endproperty
        (* vig_rank,vig_region="N" *) property R; gen_ports[0].genblk1.u.q; endproperty
        endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let (ok, report) = replay_file(&case, reduction, graph);
    assert!(ok && report["property_proved"] == true, "{report}");

    let bad = graph.replace("!dut.gen_ports", "dut.gen_ports");
    let (_, report) = replay_file(&case, reduction, &bad);
    let failure = report["rtl"]["obligations"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(failure["check"], "lemma Fixed: initial", "{report}");
    assert_eq!(failure["rtl_signals"]["dut.gen_ports[0].genblk1.u.q"], "0");
    assert_eq!(failure["rtl_signals"]["dut.gen_ports[1].genblk1.u.q"], "1");
}

#[test]
fn state_lemmas_are_replayed_before_the_graph_can_use_them() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk, input bit en);
        bit a=0,b=0; always_ff @(posedge clk) begin a<=a; b<=a; end
        Goal: assert property (@(posedge clk) s_eventually !b); endmodule"#,
    )
    .unwrap();
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let graph = r#"(* vig_target="Goal",vig_using="Both" *) module P;
        (* vig_lemma *) property Fixed; !a; endproperty
        (* vig_lemma,vig_using="Fixed" *) property NextFixed; !b; endproperty
        (* vig_lemma,vig_using="Fixed,NextFixed",vig_rule="implication" *) property Both; !(a || b); endproperty
        (* vig_node,vig_initial *) property Only; 1'b1; endproperty
        (* vig_edge,vig_from="Only",vig_to="Only" *) property Loop; 1'b1; endproperty endmodule"#;
    let (ok, report) = replay_file(&case, reduction, graph);
    assert!(ok && report["property_proved"] == true, "{report}");
    let (_, unexported) = replay_file(&case, reduction, &graph.replace(",vig_using=\"Both\"", ""));
    assert_eq!(unexported["property_proved"], false, "{unexported}");
    for (bad, check) in [
        (graph.replace("!a;", "a;"), "lemma Fixed: initial"),
        (
            graph.replace(",vig_using=\"Fixed\"", ""),
            "lemma NextFixed: preservation",
        ),
        (
            graph.replace("!(a || b);", "en;"),
            "lemma Both: pre implication",
        ),
        (graph.replace("!a;", "1'bx;"), "lemma Fixed: initial"),
    ] {
        let (_, report) = replay_file(&case, reduction, &bad);
        assert_eq!(report["rtl"]["coverage"], "LemmaFailed", "{report}");
        assert_eq!(report["property_proved"], false);
        assert_eq!(report["property_refuted"], false);
        assert_eq!(
            report["rtl"]["obligations"]
                .as_array()
                .unwrap()
                .last()
                .unwrap()["check"],
            check
        );
    }
    for invalid in ["NextFixed", "Both", "Loop", "Fixed,Fixed"] {
        let bad = graph.replace("vig_using=\"Fixed\"", &format!("vig_using=\"{invalid}\""));
        let run = replay_output(&case, reduction, &bad);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("lemma"));
    }
    let rtl = dir.path().join("dut.sv");
    let changed = fs::read_to_string(&rtl).unwrap().replace("a<=a", "a<=en");
    fs::write(rtl, changed).unwrap();
    let (_, changed) = replay_file(&case, reduction, graph);
    assert_eq!(changed["rtl"]["coverage"], "LemmaFailed");
    assert_eq!(
        changed["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .last()
            .unwrap()["check"],
        "lemma Fixed: preservation"
    );
}

#[test]
fn product_lemmas_use_sampled_safety_but_not_fairness_as_a_step_constraint() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let rtl = r#"module dut(input bit clk, d, rst);
        bit seen=1;
        always_ff @(posedge clk) seen <= d;
        Goal: assert property (@(posedge clk) s_eventually seen);
        Env: assume property (@(posedge clk) d);
        endmodule"#;
    let graph = r#"(* vig_target="Goal",vig_using="SampleLegal" *) module P;
        (* vig_lemma *) property SampleLegal; seen; endproperty
        (* vig_node,vig_initial *) property All; 1'b1; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Loop; 1'b1; endproperty endmodule"#;
    let safety = r#"{"histories":[{"name":"ok","initial":true,"update":"ok & ap1"}],
        "target":"G F ap0","assumptions":"F G ok"}"#;
    let fair = r#"{"target":"G F ap0","assumptions":"G F ap1"}"#;
    let cancellable = r#"{"histories":[{"name":"ok","initial":true,"update":"ok & (cancel0_now | ap1)"}],
        "target":"G F ap0","assumptions":"F G ok"}"#;
    for (dut, reduction, expected) in [
        (rtl.to_owned(), safety, true),
        (
            rtl.replace("always_ff @(posedge", "always_ff @(negedge"),
            safety,
            false,
        ),
        (
            rtl.replace("clk) d);", "clk) s_eventually d);"),
            fair,
            false,
        ),
        (
            rtl.replace("clk) d);", "clk) disable iff (rst) d);"),
            cancellable,
            false,
        ),
    ] {
        fs::write(dir.path().join("dut.sv"), dut).unwrap();
        let (proved, report) = replay_file(&case, reduction, graph);
        assert_eq!(proved, expected, "{report}");
        if !expected {
            assert_eq!(report["rtl"]["coverage"], "LemmaFailed", "{report}");
            let failure = report["rtl"]["obligations"]
                .as_array()
                .unwrap()
                .last()
                .unwrap();
            assert_eq!(failure["check"], "lemma SampleLegal: preservation");
            assert_eq!(failure["outcome"], "counterexample");
        }
    }
}

#[test]
fn a_sampled_operand_alias_cannot_filter_out_unknown_history_bits() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(dir.path().join("dut.sv"),
        "module dut(input bit clk, input logic [1:0] d); Goal: assert property (@(posedge clk) s_eventually $stable(d)); endmodule").unwrap();
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_observe="sampled_operand",vig_of="ap0" *) logic [1:0] prev;
        (* vig_node,vig_initial *) property N; !$isunknown(prev); endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Step; 1'b1; endproperty endmodule"#;
    let (_, report) = replay_file(&case, reduction, graph);
    assert_eq!(report["rtl"]["coverage"], "CoverageFailed");
    assert!(
        report["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["check"] == "initial coverage" && c["outcome"] == "counterexample")
    );
    for wrong in ["bit [1:0] prev", "logic prev"] {
        let run = replay_output(&case, reduction, &graph.replace("logic [1:0] prev", wrong));
        assert!(!run.status.success());
        assert!(String::from_utf8_lossy(&run.stderr).contains("2-bit four-state alias"));
    }
}

#[test]
fn nested_sampled_operands_and_record_fields_bind_to_existing_rtl_state() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk, input logic [2:0] d, input logic v);
        typedef struct packed { logic valid; logic [2:0] tag; } entry_t;
        entry_t entries[1];
        assign entries[0] = {v,d};
        Goal: assert property (@(posedge clk) s_eventually (v && ($stable(d) || $rose(v))));
        endmodule"#,
    )
    .unwrap();
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_observe="sampled_operand", vig_of="ap0.0" *) logic [2:0] prev_d;
        (* vig_observe="sampled_operand", vig_of="ap0.1" *) logic prev_v;
        (* vig_node,vig_initial *) property N; (dut.entries[0].tag === d) && (dut.entries[0].valid === v); endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Step; 1'b1; endproperty endmodule"#;
    let (_, report) = replay_file(&case, reduction, graph);
    assert_eq!(report["rtl"]["coverage"], "Proven");
    let aliases = report["atoms"][0]["graph_histories"].as_array().unwrap();
    assert_eq!(
        (&aliases[0]["vig_of"], &aliases[0]["width"]),
        (&json!("ap0.0"), &json!(3))
    );
    assert_eq!(
        (&aliases[1]["vig_of"], &aliases[1]["width"]),
        (&json!("ap0.1"), &json!(1))
    );
    let wrong = replay_output(&case, reduction, &graph.replace("\"ap0.0\"", "\"ap0\""));
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("invalid sampled_operand"));
    let impure = graph.replace(
        "(* vig_node",
        "function automatic bit invalid(); return dut.entries[0].valid; endfunction\n (* vig_node",
    );
    let wrong = replay_output(&case, reduction, &impure);
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("state dependencies must be passed"));
}

#[test]
fn last_accepted_word_can_supply_a_checked_liveness_rank() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk,go);
        bit [2:0] left=5;
        bit started=0;
        always_ff @(posedge clk) if (go && left!=0) begin left<=left-1'b1; started<=1; end
        Goal: assert property (@(posedge clk) s_eventually (left==0));
        Fair: assume property (@(posedge clk) s_eventually go);
        endmodule"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal" *) module P;
        let prev = $past(left, 1, go && left!=0, @(posedge clk));
        (* vig_node,vig_initial *) property N; !started ? left==5 : left==0 || prev>left; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Stay; 1'b1; endproperty
        (* vig_rank,vig_region="N" *) property Distance; left==0 ? 3'd0 : !started ? 3'd7 : prev; endproperty
        endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"G F ap1"}"#;
    let (ok, report) = replay_file(&case, reduction, graph);
    assert!(ok && report["property_proved"] == true, "{report}");
    let (ok, report) = replay_file(&case, reduction, &graph.replace("1, go &&", "1, !go &&"));
    assert!(!ok && report["property_proved"] == false, "{report}");
}

#[test]
fn temporal_premise_applies_to_the_same_execution_as_the_goal() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let graph = r#"(* vig_target="Goal" *) module Proof;
    (* vig_node,vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge,vig_from="Any",vig_to="Any" *) property Stay; 1'b1; endproperty endmodule"#;
    for (input, expected) in [("a", true), ("b", false)] {
        fs::write(dir.path().join("dut.sv"),format!("module dut(input bit clk,a,b); Env: assume property (@(posedge clk) s_eventually {input}); Goal: assert property (@(posedge clk) s_eventually a); endmodule")).unwrap();
        let (ok, report) = replay_file(
            &case,
            &json!({"target":"G F ap0","assumptions":if input=="a" {"G F ap0"}else{"G F ap1"}})
                .to_string(),
            graph,
        );
        assert_eq!(ok, expected, "{report}");
        assert_eq!(report["rtl"]["coverage"], "Proven");
    }
}

#[test]
fn suffix_pruning_exposes_a_region_local_rank() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk);
        bit [1:0] left=0;
        always_ff @(posedge clk) left <= left==0 ? 2'd2 : left-1'b1;
        Goal: assert property (@(posedge clk) s_eventually (left==0)); endmodule"#,
    )
    .unwrap();
    // Reload edges require a posedge at zero, outside FG(left != 0). The
    // certified bound rules out OverflowHold even on non-sampling steps.
    // Active covers all steps, including stutters in the overlapping nodes.
    let graph = r#"(* vig_target="Goal",vig_using="Bound" *) module P;
        (* vig_lemma *) property Bound; left<=2; endproperty
        (* vig_node,vig_initial *) property Prefix; left==0; endproperty
        (* vig_node *) property Outside; left!=0; endproperty
        (* vig_node *) property Active; 1'b1; endproperty
        (* vig_edge,vig_from="Prefix",vig_to="Outside" *) property Reload; 1'b1; endproperty
        (* vig_edge,vig_from="Outside",vig_to="Prefix" *) property Finish; 1'b1; endproperty
        (* vig_edge,vig_from="Outside",vig_to="Outside" *) property OverflowHold; left>2; endproperty
        (* vig_edge,vig_from="Prefix",vig_to="Active" *) property Start; 1'b1; endproperty
        (* vig_edge,vig_from="Outside",vig_to="Active" *) property Resume; 1'b1; endproperty
        (* vig_edge,vig_from="Active",vig_to="Active" *) property Count; 1'b1; endproperty
        RELOAD_EDGE
        (* vig_rank,vig_region="Active" *) property Distance; left; endproperty endmodule"#;
    let back = r#"(* vig_edge,vig_from="Active",vig_to="Outside" *) property Restart; left==0; endproperty"#;
    for edge in [back, ""] {
        let (ok, report) = replay_file(
            &case,
            r#"{"target":"G F ap0","assumptions":"True"}"#,
            &graph.replace("RELOAD_EDGE", edge),
        );
        assert!(ok && report["property_proved"] == true, "{report}");
        let entries: Vec<_> = report["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|o| o["clause"] == "clause-001")
            .collect();
        assert!(
            entries.iter().any(|o| o["scc"] == json!(["Active"])
                && o["proved_by"] == "Distance decreases on target_sample"),
            "{report}"
        );
        if edge.is_empty() {
            // Without the back edge, Prefix/Outside start as a separate SCC.
            assert!(
                entries
                    .iter()
                    .any(|o| o["scc"] == json!(["Prefix", "Outside"])
                        && o["proved_by"] == "suffix edges excluded"),
                "{report}"
            );
        }
        assert_eq!(
            entries.len(),
            if edge.is_empty() { 2 } else { 1 },
            "{report}"
        );
    }
    let scoped = graph
        .replace(",vig_using=\"Bound\"", "")
        .replace("RELOAD_EDGE", "");
    for (facts, pruned) in [("Bound", true), ("", false)] {
        let graph = scoped.replace(
            "*) property OverflowHold",
            &format!(r#",vig_using="{facts}" *) property OverflowHold"#),
        );
        let (_, report) = replay_file(
            &case,
            r#"{"target":"G F ap0","assumptions":"True"}"#,
            &graph,
        );
        assert_eq!(report["rtl"]["coverage"], "Proven", "{report}");
        assert_eq!(
            report["rtl"]["obligations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|o| o["scc"] == json!(["Prefix", "Outside"])
                    && o["proved_by"] == "suffix edges excluded"),
            pruned,
            "{report}"
        );
    }
}

#[test]
fn suffix_pruning_preserves_a_bad_loop_after_a_noneligible_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk);
        bit pending=0; always_ff @(posedge clk) pending<=1;
        Goal: assert property (@(posedge clk) s_eventually !pending); endmodule"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property Init; !pending; endproperty
        (* vig_node *) property Bad; pending; endproperty
        (* vig_edge,vig_from="Init",vig_to="Init" *) property Wait; 1'b1; endproperty
        (* vig_edge,vig_from="Init",vig_to="Bad" *) property Set; 1'b1; endproperty
        (* vig_edge,vig_from="Bad",vig_to="Bad" *) property Stay; 1'b1; endproperty endmodule"#;
    let (ok, report) = replay_file(&case, r#"{"target":"G F ap0","assumptions":"True"}"#, graph);
    assert!(!ok && report["property_proved"] == false, "{report}");
    assert_eq!(report["rtl"]["coverage"], "Proven");
    assert!(
        report["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["scc"] == json!(["Bad"]) && o["obligation"] == "missing_rank_for_scc"),
        "{report}"
    );
}

#[test]
fn phase_activation_needs_both_descent_and_recurrence_on_the_same_suffix() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let rtl = r#"module dut(input bit clk,gnt,rsp);
        bit [1:0] phase=0;
        bit again=1;
        always_ff @(posedge clk)
          if (phase==0 && gnt) phase<=1;
          else if (phase==1 && rsp) begin
            if (again) begin again<=0; phase<=0; end
            else phase<=2;
          end
        Goal: assert property (@(posedge clk) s_eventually (phase==2));
        Grant: assume property (@(posedge clk) s_eventually gnt);
        Response: assume property (@(posedge clk) s_eventually rsp);
        endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"(G F ap1) & (G F ap2)"}"#;
    // A second pass keeps both waits in one feasible suffix SCC until Advance is excluded.
    let graph = r#"(* vig_target="Goal" *) module Proof;
        (* vig_activation,vig_on="R" *) property Advance;
            (phase==0 && gnt) || (phase==1 && rsp); endproperty
        (* vig_rank,vig_region="A,B,D" *) property R; {again, (2'd2-phase)}; endproperty
        (* vig_node,vig_initial *) property A; phase==0; endproperty
        (* vig_node *) property B; phase==1; endproperty
        (* vig_node *) property D; phase==2; endproperty
        (* vig_edge,vig_from="A",vig_to="A" *) property AA; 1'b1; endproperty
        (* vig_edge,vig_from="A",vig_to="B" *) property AB; 1'b1; endproperty
        (* vig_edge,vig_from="B",vig_to="B" *) property BB; 1'b1; endproperty
        (* vig_edge,vig_from="B",vig_to="D" *) property BD; 1'b1; endproperty
        (* vig_edge,vig_from="B",vig_to="A" *) property BA; 1'b1; endproperty
        (* vig_edge,vig_from="D",vig_to="D" *) property DD; 1'b1; endproperty
        endmodule"#;
    fs::write(dir.path().join("dut.sv"), rtl).unwrap();
    let (ok, report) = replay_file(&case, reduction, graph);
    assert!(ok, "{report}");
    assert_eq!(
        report["rtl"]["obligations"][0]["activations"][0]["order_violation"],
        "Unsat"
    );
    let queries = dir.path().join("smt");
    let run = replay_output_with_args(
        &case,
        reduction,
        &graph.replace("{again, (2'd2-phase)}", "phase"),
        &["--smt-dir", queries.to_str().unwrap()],
    );
    let report: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert!(!run.status.success());
    let activation = &report["rtl"]["obligations"][0]["activations"][0];
    assert_eq!(activation["order_violation"], "Sat");
    let step = &activation["local_step_reachability_unchecked"];
    assert!(step["rank_pre"].is_string() && step["rank_post"].is_string());
    assert!(!step["rtl_signals"]["dut.phase"].is_null());
    assert!(step["values"].is_object());
    assert!(
        fs::read_to_string(step["smt2"].as_str().unwrap())
            .unwrap()
            .contains("; observation 0:")
    );
    assert!(!fs::read_dir(queries).unwrap().any(|e| {
        e.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with("rank-model-")
    }));
    // A forever-fair trace can now reach B and stay there. Its prefix contains
    // an activation, so the inactive suffix must not start at the initial node.
    fs::write(
        dir.path().join("dut.sv"),
        rtl.replace("phase<=2", "phase<=1"),
    )
    .unwrap();
    for (activation, inactive_scc) in [
        ("phase==0 && gnt", json!(["B"])),
        ("1'b0", json!(["A", "B"])),
        ("1'bx", json!(["A", "B"])),
    ] {
        let (ok, report) = replay_file(
            &case,
            reduction,
            &graph.replace("(phase==0 && gnt) || (phase==1 && rsp)", activation),
        );
        assert!(!ok, "{report}");
        let check = &report["rtl"]["obligations"][0]["activations"][0];
        assert_eq!(check["order_violation"], "Unsat");
        assert_eq!(check["obligation"], "activation_recurrence");
        assert!(
            check["inactive_components"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c["scc"] == inactive_scc && c["proved_by"].is_null()),
            "{report}"
        );
        if activation == "1'bx" {
            let example = check["inactive_components"]
                .as_array()
                .unwrap()
                .iter()
                .find_map(|c| c.get("sampled_step_reachability_unchecked"))
                .unwrap();
            assert_eq!(example["values"]["activation"], "x");
            assert_eq!(report["property_refuted"], false);
        }
    }
}

#[test]
fn inner_rank_may_restart_when_the_outer_activation_fires() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let rtl = r#"module dut(input bit clk, go);
        bit [2:0] remaining = 5;
        always_ff @(posedge clk) if (go && remaining!=0) remaining<=remaining-1'b1;
        Goal: assert property (@(posedge clk) s_eventually (remaining==0));
        Fair: assume property (@(posedge clk) s_eventually go);
        endmodule"#;
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property N; 1'b1; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Stay; 1'b1; endproperty
        (* vig_rank,vig_region="N" *) property Outer; remaining>=3; endproperty
        (* vig_activation,vig_on="Outer" *) property Cross; go && remaining==3; endproperty
        (* vig_rank,vig_region="N" *) property Inner; remaining==3 ? 3'd0 : remaining; endproperty
        (* vig_activation,vig_on="Inner" *) property Count; go && remaining!=3; endproperty
        endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"G F ap1"}"#;
    for (update, proves) in [
        ("remaining-1'b1", true),
        ("remaining==2 ? remaining : remaining-1'b1", false),
    ] {
        fs::write(
            dir.path().join("dut.sv"),
            rtl.replace("remaining-1'b1", update),
        )
        .unwrap();
        let (ok, report) = replay_file(&case, reduction, graph);
        assert_eq!(report["rtl"]["coverage"], "Proven");
        assert_eq!(ok, proves, "{report}");
        assert_eq!(report["property_refuted"], false);
    }
    // On the stalled design neither activation recurs. Two valid order
    // checks cannot discharge each other's missing progress obligation.
    let silent = graph
        .replace("go && remaining==3", "1'b0")
        .replace("go && remaining!=3", "1'bx")
        .replace("remaining==3 ? 3'd0 : remaining", "3'd0");
    let (ok, report) = replay_file(&case, reduction, &silent);
    assert!(!ok && report["property_refuted"] == false, "{report}");
    let outer = &report["rtl"]["obligations"][0]["activations"][0];
    let inner = &outer["inactive_components"][0]["activations"][0];
    for attempt in [outer, inner] {
        assert_eq!(attempt["order_violation"], "Unsat");
        assert_eq!(attempt["obligation"], "activation_recurrence");
    }
}

#[test]
fn inactive_rank_reports_the_actual_edge_and_busy_sources_without_refuting_the_goal() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk,a,b,retry);
        wire busy = a | b;
        bit done=0;
        always_ff @(posedge clk) if (!busy || retry) done<=1;
        Goal: assert property (@(posedge clk) s_eventually done);
        endmodule"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property All; 1'b1; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Stay; 1'b1; endproperty
        (* vig_rank,vig_region="All" *) property Remaining; !done; endproperty
        (* vig_activation,vig_on="Remaining" *) property Advance; !busy || retry; endproperty
        endmodule"#;
    let (ok, report) = replay_file(&case, r#"{"target":"G F ap0","assumptions":"True"}"#, graph);
    assert!(!ok && report["property_refuted"] == false, "{report}");
    let o = &report["rtl"]["obligations"][0];
    assert_eq!(o["clause"], "clause-001");
    let step =
        &o["activations"][0]["inactive_components"][0]["sampled_step_reachability_unchecked"];
    assert_eq!(step["edge"], "Stay", "{report}");
    let values = &step["values"];
    for field in [
        "activation",
        "alternative[0]",
        "alternative[1]",
        "dut.retry",
    ] {
        assert_eq!(values[field], "0", "{step}");
    }
    assert_eq!(values["dut.busy"], "1");
    assert!(values["dut.a"] == "1" || values["dut.b"] == "1");
    assert!(o.get("attempts").is_none());
}

#[test]
fn a_procedural_attempt_outlives_its_start_guard() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let reduction = r#"{"histories":[{"name":"waiting","initial":false,"update":"!ap0 & (start0 | waiting)"}],
        "target":"G F (!waiting | ap0)","assumptions":"True"}"#;
    let graph = r#"(* vig_target="Goal", vig_clause="clause-001",
        vig_prefix="E,E,E,E", vig_cycle="E,E,E,E" *) module Proof;
        (* vig_node,vig_initial *) property N; 1'b1; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property E; !done; endproperty endmodule"#;
    for (initial, refuted) in [(0, false), (1, true)] {
        fs::write(
            dir.path().join("dut.sv"),
            format!(
                "module dut(input bit clk, done);
            bit launch = {initial}; always @(posedge clk) begin
                if (launch) Goal: assert property (s_eventually done);
                launch <= 0;
            end endmodule"
            ),
        )
        .unwrap();
        let (_, report) = replay_file(&case, reduction, graph);
        assert_eq!(report["property_refuted"], refuted, "{report}");
    }
}

#[test]
fn compound_disable_cancels_between_samples_without_excusing_later_requests() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    let rtl = dir.path().join("dut.sv");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let design = "module dut(input bit clk,rst,flush,req,ack);
        bit saved; always @(posedge clk) saved <= flush;
        Goal: assert property (@(posedge clk) disable iff (rst || (flush && !clk))
            req |-> s_eventually ack); endmodule";
    let reduction = r#"{"histories":[{"name":"wait","initial":false,"update":"!ap1 & ((wait & !cancel0_since) | (ap0 & !cancel0_now))"}],
        "target":"G F (!wait | cancel0_since | ap1)","assumptions":"True"}"#;
    // With flush held high, disable is true between rises but false on every
    // rise. A prefix pulse alone cannot cancel requests made later in the loop.
    let graph = r#"(* vig_target="Goal", vig_clause="clause-001",
        vig_prefix="Pulse,Pulse,Pulse,Pulse,Free,Free,Free,Free",
        vig_cycle="Loop,Loop,Loop,Loop" *) module Proof;
        (* vig_node,vig_initial *) property N; 1'b1; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Pulse; !rst && flush && req && !ack; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Free; 1'b1; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property Loop; !rst && flush && req && !ack; endproperty endmodule"#;
    let connected = "module mon(input bit clk,rst,flush,req,ack,enable_n);
        Goal: assert property (@(posedge clk) disable iff (!enable_n)
            req |-> s_eventually ack); endmodule
        module dut(input bit clk,rst,flush,req,ack);
        bit low_flush, saved; always_comb low_flush = flush && !clk;
        always @(posedge clk) saved <= flush;
        mon m(.*, .enable_n(!(rst || low_flush))); endmodule";
    for (source, scope) in [(design, ""), (connected, "vig_scope=\"dut.m\",")] {
        fs::write(&rtl, source).unwrap();
        let graph = graph.replace("vig_target=", &format!("{scope}vig_target="));
        for (proof, expected) in [
            (graph.clone(), "Unsat"),
            // No new reset edge in this loop, but every attempt is disabled.
            (
                graph.replace("Loop; !rst && flush", "Loop; rst && !flush"),
                "Unsat",
            ),
            (
                graph.replace("Loop; !rst && flush", "Loop; !rst && !flush"),
                "Sat",
            ),
        ] {
            let (_, report) = replay_file(&case, reduction, &proof);
            assert_eq!(
                report["rtl"]["obligations"][0]["status"], expected,
                "{report}"
            );
        }
    }
    let graph = graph.replace("vig_target=", "vig_scope=\"dut.m\",vig_target=");
    let check_loop = |source: &str, proof: &str, expected: &str| {
        fs::write(&rtl, source).unwrap();
        let (_, report) = replay_file(&case, reduction, proof);
        assert_eq!(
            report["rtl"]["obligations"][0]["status"], expected,
            "{report}"
        );
    };
    let stored = connected.replace("flush && !clk", "saved && !clk");
    check_loop(&stored, &graph, "Unsat");
    check_loop(
        &stored,
        &graph.replace("Loop; !rst && flush", "Loop; !rst && !flush"),
        "Sat",
    );

    // At every rise clk && !saved is 0 -> 1 -> 0: neither boundary
    // sees the pulse. It interrupts older requests, even through a port.
    let pulse = connected.replace("flush && !clk", "clk && !saved").replace(
        "@(posedge clk) saved <= flush",
        "@(posedge clk or negedge clk) saved <= clk",
    );
    check_loop(&pulse, &graph, "Unsat");

    // A pulse before Observed does NOT disable the new attempt. An immediate
    // failure at each rise remains a failure, regardless of the intervening pulses.
    let immediate = pulse.replace("req |-> s_eventually ack", "req |-> ack");
    fs::write(&rtl, &immediate).unwrap();
    let safety = r#"{"histories":[{"name":"bad","initial":false,"update":"bad | (!cancel0_now & ap0 & !ap1)"}],"target":"F G !bad","assumptions":"True"}"#;
    let (_, report) = replay_file(&case, safety, &graph);
    assert_eq!(report["rtl"]["obligations"][0]["status"], "Sat", "{report}");
    // Conversely, on the rising edge saved becomes 1 only at commit. The
    // Observed-region value disables even a newly launched immediate check.
    fs::write(&rtl, immediate.replace("clk && !saved", "clk && saved")).unwrap();
    let (_, report) = replay_file(&case, safety, &graph);
    assert_eq!(
        report["rtl"]["obligations"][0]["status"], "Unsat",
        "{report}"
    );

    {
        fs::write(&rtl, stored.replace("saved <= flush;", "saved = flush;")).unwrap();
        let run = replay_output(&case, reduction, &graph);
        assert!(
            String::from_utf8_lossy(&run.stderr).contains("intermediate values"),
            "{run:?}"
        );
    }
    // Both registers copy the same clock. They agree at both endpoints;
    // on a rise only a saved-first commit can interrupt the pending request.
    let pair = stored
        .replace("bit low_flush, saved;", "bit low_flush, saved, other;")
        .replace("saved && !clk", "clk && saved && !other")
        .replace(
            "@(posedge clk) saved <= flush;",
            "@(posedge clk or negedge clk) begin saved <= clk; other <= clk; end",
        );
    check_loop(&pair, &graph, "Unsat");
    for assignments in [
        "other <= clk; saved <= clk;",
        "{saved, other} <= {clk, clk};",
        "other <= clk; end always @(posedge clk or negedge clk) begin saved <= clk;",
        "if (!flush) saved <= clk; other <= clk;",
    ] {
        // Reversed order, atomic concatenation, or a legitimate independent
        // scheduling choice can all leave an infinitely pending attempt.
        check_loop(
            &pair.replace("saved <= clk; other <= clk;", assignments),
            &graph,
            "Sat",
        );
    }
    let independent = pair.replace(
        "saved <= clk; other <= clk;",
        "saved <= clk; end always @(posedge clk or negedge clk) begin other <= clk;",
    );
    // Both interleavings exist; no one order may be fixed by iteration over IDs.
    check_loop(&independent, &graph, "Sat");
    check_loop(
        &independent.replace("clk && saved && !other", "clk && other && !saved"),
        &graph,
        "Sat",
    );
    // At least one of the two intermediate levels occurs in every ordering.
    check_loop(
        &independent.replace("clk && saved && !other", "clk && (saved != other)"),
        &graph,
        "Unsat",
    );
    check_loop(
        &stored
            .replace("saved && !clk", "clk && saved")
            .replace("saved <= flush;", "begin saved <= 1; saved <= 0; end"),
        &graph,
        "Unsat",
    );
    fs::write(
        &rtl,
        pair.replace("req |-> s_eventually ack", "req |-> ack"),
    )
    .unwrap();
    let (_, report) = replay_file(&case, safety, &graph);
    assert_eq!(report["rtl"]["obligations"][0]["status"], "Sat", "{report}");
    // A signal with a combinational driver may still retain a prior value.
    let latch = connected.replace(
        "always_comb low_flush = flush && !clk;",
        "bit held; always_latch if (!clk) held = flush; assign low_flush = held;",
    );
    fs::write(&rtl, latch).unwrap();
    let run = replay_output(&case, reduction, &graph);
    assert!(
        String::from_utf8_lossy(&run.stderr)
            .contains("observes held during combinational settling"),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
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
fn fifo_rank_does_not_require_a_proof_about_duplicate_reset_monitors() {
    let reduction = json!({
        "histories":[
            {"name":"req","initial":false,"update":"!ap1 & ((req & !cancel0_since) | (ap0 & !cancel0_now))"},
            {"name":"outp","initial":false,"update":"!ap4 & ((outp & !cancel0_since) | (ap3 & !cancel0_now))"},
            {"name":"fail","initial":false,"update":"fail | (!cancel0_now & !ap2) | (!cancel0_now & !ap5)"}
        ],
        "target":"G F (!req | cancel0_since | ap1)",
        "assumptions":"(G F !fail) & (G F (!outp | cancel0_since | ap4))"
    }).to_string();
    let graph = r#"(* vig_scope="fifo.u_vigil_fifo_sva", vig_target="as__fifo_transid_hsk_or_drop" *)
        module Proof;
        (* vig_observe="history", vig_of="outp" *) bit waiting;
        (* vig_node,vig_initial *) property Q;
            !$isunknown({fifo.buffer_val_reg,fifo.buffer_head_reg,fifo.buffer_tail_reg});
        endproperty
        (* vig_edge,vig_from="Q",vig_to="Q" *) property Step; 1'b1; endproperty
        (* vig_rank,vig_region="Q" *) property Drain; {$countones(fifo.buffer_val_reg), !waiting}; endproperty
        endmodule"#;
    assert!(replay("000352", &reduction, graph).0);
    let aliases = r#"(* vig_observe="cancel_history", vig_of="cancel0_since" *) bit a;
        (* vig_observe="cancel_history", vig_of="cancel0_since" *) bit b;
        (* vig_invariant,vig_on="Q" *) property Inv; a == b; endproperty"#;
    let with_inv = graph.replace("endmodule", &format!("{aliases}\nendmodule"));
    assert!(replay("000352", &reduction, &with_inv).0);
    let (ok, report) = replay("000352", &reduction, &with_inv.replace("a == b", "a != b"));
    assert!(!ok);
    assert_eq!(report["rtl"]["coverage"], "CoverageFailed");
    let initial = report["rtl"]["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["check"] == "initial coverage")
        .unwrap();
    for name in ["a", "b"] {
        assert!(
            initial["proof_observations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v["alias"] == name && v["frame"] == "pre" && v["value"] == "0")
        );
    }
    let (_, report) = replay(
        "000352",
        &reduction,
        &graph.replace("{$countones(fifo.buffer_val_reg), !waiting}", "1'b0"),
    );
    assert_eq!(report["property_proved"], false);
    let step = &report["rtl"]["obligations"][0]["local_steps_reachability_unchecked"][0]["step"];
    assert_eq!(step["strict"], true);
    assert_eq!(step["rank_pre"], "0");
    assert!(step["values"]["cancel_history.cancel0_since.pre"].is_boolean());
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
    let reduction = include_str!("../examples/reductions/delay.json");
    let proof = include_str!("fixtures/reduced/delay.sva");
    assert!(replay("000039", reduction, proof).0);
    let defaults = delay_language_defaults("000039");
    let (ok, report) = replay_file(&defaults.path().join("vigil.toml"), reduction, proof);
    assert!(!ok);
    assert_eq!(report["check"]["reduction_validated"], true);
    assert_eq!(report["rtl"]["coverage"], "CoverageFailed");
}

fn delay_language_defaults(id: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let rtl = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("benchmark/Liveness/cases/LIV-{id}/design.sv"));
    fs::copy(rtl, dir.path().join("design.sv")).unwrap();
    fs::write(
        dir.path().join("vigil.toml"),
        r#"version = 1
design = { top = "DELAY", files = ["design.sv"] }
verify = { targets = ["liveness_a"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    dir
}

#[test]
fn delay_lasso_replays_a_sampled_four_state_loop_but_not_from_known_symbolic_bits() {
    let graph = include_str!("../examples/witnesses/delay-061.sva");
    let reduction = include_str!("../examples/reductions/delay.json");
    let defaults = delay_language_defaults("000061");
    let case = defaults.path().join("vigil.toml");
    let (_, report) = replay_file(&case, reduction, graph);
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
    let (_, report) = replay("000061", reduction, graph);
    assert_eq!(report["property_refuted"], false, "{report}");
    assert_eq!(report["rtl"]["obligations"][0]["status"], "Unsat");

    // Same benchmark and reduction, without relying on an identical final state
    // or specifying the phase in which the recurrent region is entered.
    let region = r#"(* vig_scope="DELAY", vig_target="liveness_a", vig_clause="clause-001",
       vig_prefix="Stay", vig_cycle="Stay,Stay,Stay,Stay", vig_recurrent="Trap" *) module Proof;
    (* vig_node, vig_initial *) property Trap; (cnt === 'x) && !rst; endproperty
    (* vig_edge,vig_from="Trap",vig_to="Trap" *) property Stay; !rst; endproperty endmodule"#;
    let (_, report) = replay_file(&case, reduction, region);
    assert_eq!(report["property_refuted"], true, "{report}");
    assert_eq!(report["rtl"]["obligations"][0]["kind"], "recurrent_region");
    let (_, seeded) = replay("000061", reduction, region);
    assert_eq!(
        seeded["rtl"]["obligations"][0]["checks"][0]["status"],
        "Unsat"
    );

    let hinted = region.replace(
        "vig_node, vig_initial",
        r#"vig_node, vig_initial, vig_precheck="control_first", vig_precheck_seconds=5"#,
    );
    let (_, live) = replay_file(&case, reduction, &hinted);
    assert_eq!(live["property_refuted"], true);
    assert_eq!(live["rtl"]["obligations"][0]["query"]["status"], "Sat");
    assert_eq!(live["rtl"]["obligations"][0]["query"]["timeout_ms"], 5000);
    let (_, dead) = replay("000061", reduction, &hinted);
    assert_eq!(dead["rtl"]["obligations"][0]["pruned"], false);
    assert_eq!(
        dead["rtl"]["obligations"][1]["checks"][0]["status"],
        "Unsat"
    );
    assert_eq!(dead["property_proved"], false);
    assert_eq!(dead["property_refuted"], false);
    let (_, upper) = replay_file(&case, reduction, &hinted.replace("seconds=5", "seconds=15"));
    assert_eq!(upper["rtl"]["obligations"][0]["query"]["timeout_ms"], 15000);
    for seconds in ["4", "16"] {
        let output = replay_output(
            &case,
            reduction,
            &hinted.replace("seconds=5", &format!("seconds={seconds}")),
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success());
        assert!(
            stderr.contains("vig_precheck_seconds requires an integer from 5 to 15"),
            "{stderr}"
        );
    }
}

#[test]
fn control_precheck_excludes_only_impossible_edges_not_a_live_bad_scc() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(dir.path().join("dut.sv"), "module dut(input bit clk,a); bit q=0,t=0; always_ff @(posedge clk) begin q<=1; t<=a; end Goal: assert property (@(posedge clk) s_eventually a); endmodule").unwrap();
    let proof = r#"(* vig_target="Goal",vig_smt_seconds=45 *) module P;
      (* vig_node,vig_initial,vig_precheck="control_first" *) property Zero; !q; endproperty
      (* vig_node *) property One; q; endproperty
      (* vig_precheck_support,vig_on="Zero" *) property TraceT; t; endproperty
      (* vig_edge,vig_from="Zero",vig_to="Zero" *) property Hold; !t; endproperty
      (* vig_edge,vig_from="Zero",vig_to="Zero" *) property HoldOther; t; endproperty
      (* vig_edge,vig_from="Zero",vig_to="One" *) property Set; 1'b1; endproperty
      (* vig_edge,vig_from="One",vig_to="Zero" *) property Back; 1'b1; endproperty
      (* vig_edge,vig_from="One",vig_to="One" *) property Stay; 1'b1; endproperty endmodule"#;
    let red = r#"{"target":"G F ap0","assumptions":"True"}"#;
    for seconds in [4, 46] {
        let output = replay_output(
            &case,
            red,
            &proof.replace("seconds=45", &format!("seconds={seconds}")),
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success());
        assert!(
            stderr.contains("vig_smt_seconds requires an integer from 5 to 45"),
            "{stderr}"
        );
    }
    let (_, report) = replay_file(&case, red, proof);
    assert_eq!(report["rtl"]["coverage"], "Proven");
    let edges = report["rtl"]["obligations"].as_array().unwrap();
    let ordered: Vec<_> = edges
        .iter()
        .filter(|e| e["kind"] == "edge_precheck")
        .map(|e| {
            (
                e["edge"].as_str().unwrap(),
                e["query"]["stage"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        ordered,
        [
            ("Hold", "endpoint"),
            ("Hold", "TraceT"),
            ("HoldOther", "endpoint"),
            ("HoldOther", "TraceT"),
            ("Back", "endpoint")
        ]
    );
    for (name, expected) in [("Back", true), ("Hold", false)] {
        let edge = edges.iter().find(|e| e["edge"] == name).unwrap();
        assert_eq!(edge["pruned"], expected);
        assert_eq!(edge["query"]["timeout_ms"], 15000);
    }
    assert_eq!(report["property_proved"], false);
    assert_eq!(report["property_refuted"], false);
    let stages: Vec<_> = edges.iter().filter(|e| e["edge"] == "Hold").collect();
    assert_eq!(stages.len(), 2);
    assert_eq!(stages[0]["query"]["rtl_updates"], 1);
    assert_eq!(stages[1]["query"]["rtl_updates"], 2);
    assert!(stages.iter().all(|e| e["query"]["status"] == "Sat"));
    let no_hint = proof
        .replace(",vig_precheck=\"control_first\"", "")
        .replace(
            "(* vig_precheck_support,vig_on=\"Zero\" *) property TraceT; t; endproperty",
            "",
        );
    assert_eq!(
        replay_file(&case, red, &no_hint).1["property_proved"],
        false
    );
}

#[test]
fn adjacent_cycle_guards_check_the_clock_protocol_including_the_back_edge() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(dir.path().join("dut.sv"), "module dut(input bit clk,a); Goal: assert property (@(posedge clk) s_eventually a); endmodule").unwrap();
    let graph = r#"(* vig_target="Goal",vig_clause="clause-001",vig_cycle="High,Fall,Low,Rise" *) module P;
      (* vig_node,vig_initial *) property Any; 1'b1; endproperty
      (* vig_edge,vig_from="Any",vig_to="Any" *) property High; clk && !a; endproperty
      (* vig_edge,vig_from="Any",vig_to="Any" *) property Fall; clk && !a; endproperty
      (* vig_edge,vig_from="Any",vig_to="Any" *) property Low; !clk && !a; endproperty
      (* vig_edge,vig_from="Any",vig_to="Any" *) property Rise; !clk && a; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let (_, bad) = replay_file(&case, reduction, graph);
    let pair = &bad["rtl"]["obligations"][0];
    assert_eq!(pair["kind"], "infeasible_cycle_pair", "{bad}");
    assert_eq!(
        (&pair["from_edge"], &pair["to_edge"]),
        (&json!("Rise"), &json!("High"))
    );
    assert_eq!(bad["property_refuted"], false);
    // Repair the guard and start the listed cycle at low clock. The ordinary
    // closed fair-lasso query, not a SAT pair, must now establish refutation.
    let repaired = graph
        .replace("High,Fall,Low,Rise", "Low,Rise,High,Fall")
        .replace("!clk && a;", "!clk && !a;");
    let (_, good) = replay_file(&case, reduction, &repaired);
    assert_eq!(good["property_refuted"], true, "{good}");
}

#[test]
fn lasso_must_close_real_storage_and_history_and_satisfy_fairness_on_its_cycle() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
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
        run(4, 4, r#"{"target":"G F ap0","assumptions":"G F ap0"}"#)["property_refuted"],
        false
    );
    let region = format!(
        "(* vig_clause=\"clause-001\", vig_cycle=\"Step,Step,Step,Step\", vig_recurrent=\"Any\" *)\n{graph}"
    );
    let fair = replay_file(
        &case,
        r#"{"target":"G F ap0","assumptions":"G F ap0"}"#,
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
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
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
    let case = dir.path().join("vigil.toml");
    fs::write(dir.path().join("dut.sv"),"module dut(input bit clk, other, a); Goal: assert property (@(posedge clk) s_eventually a); endmodule").unwrap();
    let graph = r#"(* vig_target="Goal", vig_clause="clause-001", vig_cycle="Stay,Stay,Stay,Stay" *) module Proof;
    (* vig_node,vig_initial *) property Any; !other; endproperty
    (* vig_edge,vig_from="Any",vig_to="Any" *) property Stay; !a; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let run = |progress: bool, g: &str| {
        fs::write(
            &case,
            clock_manifest(json!([{"signal":"clk"},{"signal":"other","progress":progress}])),
        )
        .unwrap();
        replay_file(&case, reduction, g).1
    };
    assert_eq!(run(false, graph)["property_refuted"], true);
    assert_eq!(run(true, graph)["property_refuted"], false);
    assert_eq!(
        run(false, &graph.replace("!other;", "!clk;"))["property_refuted"],
        false
    );
}

#[test]
fn negated_clock_single_sample_premises_constrain_only_their_own_edge() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let rtl = r#"module dut(input bit clk,d);
        bit seen=1; always_ff @(negedge clk) seen <= d;
        Env: assume property (@(posedge !clk) disable iff (1'b0) 1'b1 and 1'b1 |-> d);
        Goal: assert property (@(posedge clk) s_eventually seen); endmodule"#;
    let graph = r#"(* vig_target="Goal", vig_using="Good" *) module P;
        (* vig_lemma *) property Good; seen; endproperty
        (* vig_node,vig_initial *) property All; 1'b1; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Step; 1'b1; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let path = dir.path().join("dut.sv");
    for (edge, expected) in [("negedge clk", true), ("posedge clk", false)] {
        fs::write(
            &path,
            rtl.replace("always_ff @(negedge clk)", &format!("always_ff @({edge})")),
        )
        .unwrap();
        let (_, report) = replay_file(&case, reduction, graph);
        assert_eq!(report["cross_clock_step_assumptions"], json!(["Env"]));
        assert_eq!(report["property_proved"], expected, "{report}");
    }
    fs::write(&path, rtl.replace("|-> d", "|=> d")).unwrap();
    let rejected = replay_output(&case, reduction, graph);
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("missing clock domain: negedge clk")
    );
    let temporal = r#"{"target":"G F ap0","assumptions":"True","clock_assumptions":[{
        "clock":"negedge clk","assumptions":"G F ok","histories":[
            {"name":"triggered","initial":false,"update":"!cancel0_now & ap1"},
            {"name":"ok","initial":true,"update":"ok & (!triggered | cancel0_since | ap2)"}]}]}"#;
    // After the first falling edge there are no new exceptions: seen can
    // become false only if the absorbing premise monitor fails as well.
    let proof = r#"(* vig_target="Goal", vig_using="NoPulse" *) module P;
        (* vig_observe="history", vig_of="triggered" *) bit armed;
        (* vig_observe="history", vig_of="ok" *) bit ok;
        (* vig_observe="cancel_history", vig_of="cancel0_since" *) bit pulse;
        (* vig_lemma *) property NoPulse; !pulse; endproperty
        (* vig_node,vig_initial *) property New; !armed && ok; endproperty
        (* vig_node *) property Gap; armed && ok && !seen; endproperty
        (* vig_node *) property Live; armed && ok && seen; endproperty
        (* vig_node *) property Bad; !ok; endproperty
        (* vig_edge,vig_from="New",vig_to="New" *) property NN; 1'b1; endproperty
        (* vig_edge,vig_from="New",vig_to="Gap" *) property NG; 1'b1; endproperty
        (* vig_edge,vig_from="New",vig_to="Live" *) property NL; 1'b1; endproperty
        (* vig_edge,vig_from="Gap",vig_to="Gap" *) property GG; 1'b1; endproperty
        (* vig_edge,vig_from="Gap",vig_to="Live" *) property GL; 1'b1; endproperty
        (* vig_edge,vig_from="Gap",vig_to="Bad" *) property GB; 1'b1; endproperty
        (* vig_edge,vig_from="Live",vig_to="Live" *) property LL; 1'b1; endproperty
        (* vig_edge,vig_from="Live",vig_to="Bad" *) property LB; 1'b1; endproperty
        (* vig_edge,vig_from="Bad",vig_to="Bad" *) property BB; 1'b1; endproperty endmodule"#;
    for (edge, refuted) in [("negedge clk", false), ("posedge clk", true)] {
        fs::write(
            &path,
            rtl.replace("|-> d", "|=> d")
                .replace("always_ff @(negedge clk)", &format!("always_ff @({edge})")),
        )
        .unwrap();
        let (_, proved) = replay_file(&case, temporal, proof);
        assert_eq!(proved["property_proved"], !refuted, "{proved}");
        let (_, report) = replay_file(&case, temporal, ANY_LOOP);
        assert_eq!(report["check"]["reduction_validated"], true);
        assert_eq!(report["property_refuted"], refuted, "{report}");
    }
}

#[test]
fn independently_progressing_clocks_complete_a_request_acknowledgement() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    let config = |a, b| {
        clock_manifest(json!([{"signal":"clk_a","progress":a},{"signal":"clk_b","progress":b}]))
    };
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit clk_a, clk_b);
        bit req=0, ack=0;
        always_ff @(posedge clk_a) req <= 1;
        always_ff @(posedge clk_b) ack <= req;
        Goal: assert property (@(posedge clk_a) s_eventually ack); endmodule"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property Idle; !req; endproperty
        (* vig_node *) property Pending; req && !ack; endproperty
        (* vig_node *) property Done; req && ack; endproperty
        (* vig_edge,vig_from="Idle",vig_to="Idle" *) property Wait; 1'b1; endproperty
        (* vig_edge,vig_from="Idle",vig_to="Pending" *) property Send; 1'b1; endproperty
        (* vig_edge,vig_from="Idle",vig_to="Done" *) property Ready; 1'b1; endproperty
        (* vig_edge,vig_from="Pending",vig_to="Pending" *) property Busy; 1'b1; endproperty
        (* vig_edge,vig_from="Pending",vig_to="Done" *) property Receive; 1'b1; endproperty
        (* vig_edge,vig_from="Done",vig_to="Done" *) property Hold; 1'b1; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let route = graph.replace("vig_target=\"Goal\"", "vig_target=\"Goal\",vig_clause=\"clause-001\",vig_prefix=\"Send\",vig_cycle=\"Busy,Busy,Busy,Busy\"");
    for progress in [true, false] {
        fs::write(&case, config(true, progress)).unwrap();
        let (_, proof) = replay_file(&case, reduction, graph);
        assert_eq!(proof["property_proved"], progress, "{proof}");
        let (_, witness) = replay_file(&case, reduction, &route);
        assert_eq!(witness["property_refuted"], !progress, "{witness}");
    }
    fs::write(&case, config(false, true)).unwrap();
    let err = replay_output(&case, reduction, graph);
    assert!(String::from_utf8_lossy(&err.stderr).contains("does not have guaranteed progress"));
}

#[test]
fn fair_lasso_can_take_the_two_rising_edges_on_different_steps() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(
        &case,
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "a", progress = true }, { signal = "b", progress = true }]
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        r#"module dut(input bit a,b);
        Goal: assert property (@(posedge a) s_eventually 1'b0); endmodule"#,
    )
    .unwrap();
    let graph = r#"(* vig_target="Goal",vig_clause="clause-001",vig_cycle="Step,Step,Step,Step" *) module P;
        (* vig_node,vig_initial *) property Opposite; a != b; endproperty
        (* vig_edge,vig_from="Opposite",vig_to="Opposite" *) property Step; 1'b1; endproperty endmodule"#;
    let (_, report) = replay_file(&case, r#"{"target":"G F ap0","assumptions":"True"}"#, graph);
    assert_eq!(report["property_refuted"], true, "{report}");
}

#[test]
fn property_local_variable_proves_and_refutes_with_rigid_symbolic_constant() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let rtl = r#"module dut(input bit clk, req, input logic [3:0] addr);
        logic [3:0] piped = 4'd0;
        always_ff @(posedge clk) piped <= addr;
        property p;
            logic [3:0] saved;
            req ##0 (1'b1, saved = addr) |-> s_eventually (piped == saved);
        endproperty
        Goal: assert property (@(posedge clk) p);
        endmodule"#;
    fs::write(dir.path().join("dut.sv"), rtl).unwrap();
    let reduction = r#"{
        "histories":[{"name":"pending","initial":false,"update":"((ap0 & ap1 & local_eq0) | pending) & !ap2"}],
        "target":"G F (!pending | ap2)",
        "assumptions":"True"
    }"#;
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_observe="history", vig_of="pending" *) bit pending;
        (* vig_observe="local_var", vig_of="saved" *) logic [3:0] saved_v;
        (* vig_node, vig_initial *) property Idle; !pending; endproperty
        (* vig_node *) property Wait; pending && (piped === saved_v) && !$isunknown(saved_v); endproperty
        (* vig_edge, vig_from="Idle", vig_to="Idle" *) property E_ii; 1'b1; endproperty
        (* vig_edge, vig_from="Idle", vig_to="Wait" *) property E_iw; 1'b1; endproperty
        (* vig_edge, vig_from="Wait", vig_to="Idle" *) property E_wi; 1'b1; endproperty
        (* vig_edge, vig_from="Wait", vig_to="Wait" *) property E_ww; 1'b1; endproperty
        endmodule"#;
    // With 2-state addr input, piped matches saved_v on the next cycle.
    // Force addr to be 2-state by using input bit [3:0] addr for the true case.
    fs::write(
        dir.path().join("dut.sv"),
        rtl.replace("input logic [3:0] addr", "input bit [3:0] addr"),
    )
    .unwrap();
    let (ok, report) = replay_file(&case, reduction, graph);
    assert!(ok, "{report}");
    assert_eq!(report["property_proved"], true, "{report}");

    // When piped drops updates (piped <= 4'd0), the rigid local variable must
    // yield a valid counterexample lasso (e.g. addr == 4'd1 != 4'd0).
    fs::write(
        dir.path().join("dut.sv"),
        rtl.replace("input logic [3:0] addr", "input bit [3:0] addr")
            .replace("piped <= addr;", "piped <= 4'd0;"),
    )
    .unwrap();
    let route = r#"(* vig_target="Goal", vig_clause="clause-001", vig_prefix="Start,Start,Start,Start", vig_cycle="Loop,Loop,Loop,Loop" *) module P;
        (* vig_observe="history", vig_of="pending" *) bit pending;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Start; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Loop; pending; endproperty
        endmodule"#;
    let (_, report) = replay_file(&case, reduction, route);
    assert_eq!(report["property_refuted"], true, "{report}");
}

#[test]
fn lasso_must_close_the_interval_gap_not_just_clock_phases() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(
        &case,
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "a" }, { signal = "b", interval = { reference = "a", min_edges = 2, max_edges = 2, initial_gap = 0 } }]
"#,
    )
    .unwrap();
    fs::write(dir.path().join("dut.sv"), "module dut(input bit a,b); Goal: assert property (@(posedge a) s_eventually 1'b0); endmodule").unwrap();
    // Four steps can close a's phase by stalling b, but then the count grows by two.
    // Eight steps permit two complete a cycles and one complete b cycle.
    for (length, refuted) in [(4, false), (8, true)] {
        let cycle = vec!["Step"; length].join(",");
        let graph = format!(
            r#"(* vig_target="Goal",vig_clause="clause-001",vig_cycle="{cycle}" *) module P;
            (* vig_observe="clock_phase", vig_of="b" *) logic [1:0] phase;
            (* vig_observe="clock_gap", vig_of="b" *) bit [1:0] gap;
            (* vig_node,vig_initial *) property Any; phase[1] == b && gap <= 2; endproperty
            (* vig_edge,vig_from="Any",vig_to="Any" *) property Step; 1'b1; endproperty endmodule"#
        );
        let (_, report) = replay_file(
            &case,
            r#"{"target":"G F ap0","assumptions":"True"}"#,
            &graph,
        );
        assert_eq!(report["property_refuted"], refuted, "{report}");
        if refuted {
            let (_, impossible) = replay_file(
                &case,
                r#"{"target":"G F ap0","assumptions":"True"}"#,
                &graph.replace("gap <= 2", "gap == 0"),
            );
            assert_eq!(impossible["property_refuted"], false, "{impossible}");
        }
    }
}

// Each wire has its own VIR SignalId (even when driven by the same input).
// Thus these are real multi-branch assumptions, not syntactic tautologies.
fn streett_case(
    dir: &std::path::Path,
    pairs: &[(String, String)],
    second_fg: bool,
) -> (std::path::PathBuf, String) {
    let case = dir.join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let mut rtl = format!(
        "module dut(input bit clk,x,y,done, input bit [{}:0] ready,waiting); Goal:assert property (@(posedge clk) s_eventually done);\n",
        pairs.len() - 1
    );
    let mut assumptions = vec![];
    let second = if second_fg {
        "s_eventually always"
    } else {
        "always s_eventually"
    };
    for (i, (r, w)) in pairs.iter().enumerate() {
        rtl += &format!(
            "wire r{i}={r}, w{i}={w}; E{i}: assume property (@(posedge clk) (s_eventually always r{i}) or ({second} w{i}));\n"
        );
        assumptions.push(format!(
            "(F G ap{} | {} ap{})",
            2 * i + 1,
            if second_fg { "F G" } else { "G F" },
            2 * i + 2
        ));
    }
    fs::write(dir.join("dut.sv"), rtl + "endmodule").unwrap();
    (
        case,
        json!({"target":"G F ap0","assumptions":assumptions.join(" & ")}).to_string(),
    )
}
const STREETT_GRAPH: &str = r#"(* vig_target="Goal" *) module P;
(* vig_node,vig_initial *) property Any; 1'b1; endproperty
(* vig_edge,vig_from="Any",vig_to="Any" *) property Step; 1'b1; endproperty endmodule"#;

// Count decisions and reject any separate model-extraction solve.
fn inspect_rank(rtl: &str, assumptions: &str) -> (Value, (usize, usize)) {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(dir.path(), rtl);
    let graph = STREETT_GRAPH.replace(
        "endmodule",
        r#"(* vig_rank,vig_region="Any" *) property R; q; endproperty endmodule"#,
    );
    let reduction = json!({"target":"G F ap0", "assumptions":assumptions});
    let queries = dir.path().join("smt");
    let run = replay_output_with_args(
        &case,
        &reduction.to_string(),
        &graph,
        &["--smt-dir", queries.to_str().unwrap()],
    );
    let mut report: Value = serde_json::from_slice(&run.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&run.stderr)));
    let mut observed = 0;
    let mut plain = 0;
    for entry in fs::read_dir(queries).unwrap().map(Result::unwrap) {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        assert!(!name.starts_with("rank-model-"));
        if name.starts_with("rank-") {
            if fs::read_to_string(entry.path())
                .unwrap()
                .contains("; observation 0:")
            {
                observed += 1;
            } else {
                plain += 1;
            }
        }
    }
    (report["rtl"].take(), (observed, plain))
}

#[test]
fn nonincreasing_is_checked_once_across_justice_streett_and_well() {
    let rtl = "module dut(input bit clk, done, a,b,c,d,e); bit q=1; wire never=1'b0;
        always_ff @(posedge clk) q<=!q;
        Goal: assert property (@(posedge clk) s_eventually done);
        A: assume property (@(posedge clk) s_eventually a);
        B: assume property (@(posedge clk) s_eventually b);
        C: assume property (@(posedge clk) s_eventually c);
        D: assume property (@(posedge clk) s_eventually d);
        E: assume property (@(posedge clk) (s_eventually always never) or (always s_eventually e)); endmodule";
    let fair = "G F ap1 & G F ap2 & G F ap3 & G F ap4 & (F G ap5 | G F ap6)";
    let (report, decisions) = inspect_rank(rtl, fair);
    assert_eq!(report["property_proved"], false, "{report}");
    assert_eq!(decisions, (1, 0), "{report}");
    let o = &report["obligations"][0];
    let failure = &o["local_steps_reachability_unchecked"][0];
    assert_eq!(failure["obligation"], "rank_nonincreasing");
    assert_eq!(failure["step"]["rank_pre"], "0");
    assert_eq!(failure["step"]["rank_post"], "1");
    assert_eq!(failure["step"]["rtl_signals"]["dut.q"], json!(["0", "1"]));
    assert!(failure["step"]["values"].is_object());
    assert!(o.get("attempts").is_none());

    // Nontrivial plateau: passes nonincrease, but all four justice events and
    // the pure-GF probe admit a triggered step with no strict descent.
    let (report, decisions) = inspect_rank(&rtl.replace("q<=!q", "q<=q && a"), fair);
    assert_eq!(report["property_proved"], false, "{report}");
    assert_eq!(decisions, (1 + 4, 1), "{report}");
    let o = &report["obligations"][0];
    assert_eq!(o["equal_rank"][0]["rank"], "R");
    let failure = &o["local_steps_reachability_unchecked"][0];
    assert_eq!(failure["obligation"], "rank_order");
    let step = &failure["step"];
    assert_eq!(step["strict"], true);
    assert_eq!(step["rank_pre"], step["rank_post"]);
    assert_eq!(step["values"][failure["event"].as_str().unwrap()], true);
}

#[test]
fn fg_streett_rechecks_nonincreasing_on_the_restricted_steps() {
    let (report, decisions) = inspect_rank("module dut(input bit clk, reload);
        bit [1:0] q=3; wire drain=!reload, never=1'b0;
        always_ff @(posedge clk) if (reload) q<=3; else if (q!=0) q<=q-1'b1;
        Goal: assert property (@(posedge clk) s_eventually (q==0));
        Fair: assume property (@(posedge clk) (s_eventually always drain) or (always s_eventually never)); endmodule", "F G ap1 | G F ap2");
    // Reload permits an increase globally. On the FG drain branch, q must
    // decrease at every target sample of the bad suffix; GF never is absent.
    assert_eq!(report["property_proved"], true, "{report}");
    assert_eq!(decisions, (1, 2), "{report}"); // restricted nonincrease and strict descent are speculative
    assert!(
        report["obligations"][0]["proved_by"]
            .as_str()
            .unwrap()
            .starts_with("Streett")
    );
}

#[test]
fn twenty_distinct_streett_constraints_propagate_without_a_split() {
    let dir = tempfile::tempdir().unwrap();
    let mut pairs: Vec<_> = (0..20)
        .map(|i| (format!("!ready[{i}]"), format!("!waiting[{i}]")))
        .collect();
    // The first constraint forces GF x. Neither branch of the second can
    // then occur. The other 18 constraints remain genuinely distinct APs.
    pairs[0] = ("1'b0".into(), "x".into());
    pairs[1] = ("!x".into(), "1'b0".into());
    let (case, reduction) = streett_case(dir.path(), &pairs, false);
    let (ok, report) = replay_file(&case, &reduction, STREETT_GRAPH);
    assert!(ok, "{report}");
    let reason = report["rtl"]["obligations"][0]["proved_by"]
        .as_str()
        .unwrap();
    assert!(
        reason.starts_with("Streett") && !reason.contains("split"),
        "{reason}"
    );
}
#[test]
fn lazy_streett_split_covers_all_branches_or_leaves_the_graph_unproved() {
    let dir = tempfile::tempdir().unwrap();
    let pairs =
        [("x", "y"), ("!x", "y"), ("x", "!y"), ("!x", "!y")].map(|(a, b)| (a.into(), b.into()));
    for n in [4, 3] {
        let (case, reduction) = streett_case(dir.path(), &pairs[..n], true);
        let (ok, report) = replay_file(&case, &reduction, STREETT_GRAPH);
        assert_eq!(ok, n == 4, "{report}");
        assert_eq!(report["property_refuted"], false);
        if ok {
            assert!(
                report["rtl"]["obligations"][0]["proved_by"]
                    .as_str()
                    .unwrap()
                    .contains("split")
            );
        }
    }
}
#[test]
fn streett_witness_accepts_either_branch_but_not_an_unfair_round() {
    let dir = tempfile::tempdir().unwrap();
    let witness = STREETT_GRAPH
        .replace(
            "vig_target=",
            r#"vig_clause="clause-001",vig_cycle="Step,Step,Step,Step",vig_target="#,
        )
        .replace("property Any; 1'b1", "property Any; !done");
    for (r, w, refuted) in [
        ("1'b1", "1'b0", true),
        ("1'b0", "1'b1", true),
        ("1'b0", "1'b0", false),
    ] {
        let (case, reduction) = streett_case(dir.path(), &[(r.into(), w.into())], false);
        for g in [
            witness.clone(),
            witness.replace("vig_target=", r#"vig_recurrent="Any",vig_target="#),
        ] {
            let (_, report) = replay_file(&case, &reduction, &g);
            assert_eq!(report["property_refuted"], refuted, "{report}");
        }
    }
    let (case, reduction) = streett_case(dir.path(), &[("x".into(), "y".into())], true);
    assert_eq!(
        replay_file(&case, &reduction, &witness).1["property_refuted"],
        true
    );
    let run = replay_output(
        &case,
        &reduction,
        &witness.replace("vig_target=", r#"vig_recurrent="Any",vig_target="#),
    );
    assert!(String::from_utf8_lossy(&run.stderr).contains("single-FG Streett"));
}

#[test]
fn factored_cycle_acceptance_checks_every_fg_step_and_each_gf_separately() {
    let dir = tempfile::tempdir().unwrap();
    let (case, _) = streett_case(dir.path(), &[("x".into(), "y".into())], false);
    let witness=STREETT_GRAPH.replace("vig_target=",r#"vig_clause="clause-001",vig_cycle="Step,Step,Step,Step,Step,Step,Step,Step",vig_target="#);
    // The FG alternative holds at only one of the two samples. With two
    // opposite GF events both must be seen, but not at the same sample.
    let rtl="module dut(input bit clk,done); bit phase=0; always @(posedge clk) phase<=!phase; Goal: assert property (@(posedge clk) s_eventually done);
    wire a=phase, b=!phase; Env1: assume property (@(posedge clk) (s_eventually always phase) or (always s_eventually a)); Env2: assume property (@(posedge clk) (s_eventually always phase) or (always s_eventually b)); endmodule";
    let reduction =
        r#"{"target":"G F ap0","assumptions":"(F G ap1 | G F ap2) & (F G ap1 | G F ap3)"}"#;
    for (b, refuted) in [("!phase", true), ("1'b0", false)] {
        fs::write(
            dir.path().join("dut.sv"),
            rtl.replace("b=!phase", &format!("b={b}")),
        )
        .unwrap();
        let (_, report) = replay_file(&case, reduction, &witness);
        assert_eq!(report["property_refuted"], refuted, "{report}");
        if refuted {
            assert_eq!(
                report["rtl"]["obligations"][0]["frames"]
                    .as_array()
                    .unwrap()
                    .len(),
                8
            );
        }
    }
}

/// Allow a stem for monitor initialization, then close on all physical cells.
const ANY_LOOP: &str = r#"(* vig_target="Goal",vig_clause="clause-001",vig_prefix="Step,Step,Step,Step",vig_cycle="Step,Step,Step,Step" *) module P;
    (* vig_node,vig_initial *) property All; 1'b1; endproperty
    (* vig_edge,vig_from="All",vig_to="All" *) property Step; 1'b1; endproperty endmodule"#;

#[test]
fn multi_clock_handshake_requires_receiver_fairness_on_its_own_word() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property Idle; !req; endproperty
        (* vig_node *) property Pending; req && !ack; endproperty
        (* vig_node *) property Done; req && ack; endproperty
        (* vig_edge,vig_from="Idle",vig_to="Idle" *) property Wait; 1'b1; endproperty
        (* vig_edge,vig_from="Idle",vig_to="Pending" *) property Send; 1'b1; endproperty
        (* vig_edge,vig_from="Idle",vig_to="Done" *) property Ready; 1'b1; endproperty
        (* vig_edge,vig_from="Pending",vig_to="Pending" *) property Busy; 1'b1; endproperty
        (* vig_edge,vig_from="Pending",vig_to="Done" *) property Receive; 1'b1; endproperty
        (* vig_edge,vig_from="Done",vig_to="Done" *) property Hold; 1'b1; endproperty endmodule"#;
    for interval in [false, true] {
        let mut clocks =
            json!([{"signal":"clk","progress":true},{"signal":"receiver","progress":true}]);
        let mut domain = json!({"clock":"posedge receiver","assumptions":"G F ap1"});
        let mut env = String::new();
        let mut graph = graph.to_owned();
        if interval {
            clocks[1]["progress"] = false.into(); // Inherits progress from the reference.
            clocks[1]["interval"] = json!({"reference":"clk","min_edges":1,"max_edges":10});
            env.push_str("Delay: assume property (@(posedge receiver) ##1 !rst); Sticky: restrict property (@(posedge receiver) !rst |=> !rst);");
            domain["assumptions"] = json!("(F G safe) & (G F ap2)");
            domain["histories"] = json!([
                {"name":"first","initial":true,"update":"False"},
                {"name":"prev","initial":false,"update":"ap1"},
                {"name":"safe","initial":true,"update":"safe & (first | ap1) & (!prev | ap1)"}]);
            graph = graph
                .replace(
                    "module P;",
                    r#"module P;
                (* vig_observe="history",vig_of="prev" *) bit previous;
                (* vig_lemma *) property Mirror; previous == sampled; endproperty"#,
                )
                .replace(
                    "vig_target=\"Goal\"",
                    "vig_target=\"Goal\",vig_using=\"Mirror\"",
                );
        }
        fs::write(&case, clock_manifest(clocks.clone())).unwrap();
        let reduction =
            json!({"target":"G F ap0","assumptions":"True","clock_assumptions":[domain]})
                .to_string();
        for broken in [false, true] {
            let enabled = if broken { "1'b0" } else { "ready" };
            fs::write(dir.path().join("dut.sv"),format!(r#"module dut(input bit clk,receiver,ready,rst);
                bit req=0, ack=0, sampled=0;
                always_ff @(posedge clk) req <= 1;
                always_ff @(posedge receiver) begin sampled <= !rst; if (req && {enabled}) ack <= 1; end
                {env} Fair: assume property (@(posedge receiver) s_eventually ready);
                Goal: assert property (@(posedge clk) s_eventually ack); endmodule"#)).unwrap();
            let (_, proof) = replay_file(&case, &reduction, &graph);
            assert_eq!(proof["property_proved"], !broken, "{proof}");
            let (_, witness) = replay_file(&case, &reduction, ANY_LOOP);
            assert_eq!(witness["property_refuted"], broken, "{witness}");
        }
        if !interval {
            clocks[1]["progress"] = false.into();
            fs::write(&case, clock_manifest(clocks.clone())).unwrap();
            for certificate in [graph.as_str(), ANY_LOOP] {
                let run = replay_output(&case, &reduction, certificate);
                assert!(String::from_utf8_lossy(&run.stderr).contains(
                    "cross-clock premise clock posedge receiver does not have guaranteed progress"
                ));
            }
        }
    }
}

#[test]
fn cross_clock_streett_branches_only_see_the_receiver_edge() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(
        &case,
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "a", progress = true }, { signal = "b", progress = true }]
"#,
    )
    .unwrap();
    // b is always low in the preponed sample of posedge b, but not on all global steps.
    for (justice, suffix, refuted) in [("b", "b", false), ("!b", "b", true), ("b", "!b", true)] {
        fs::write(dir.path().join("dut.sv"),format!(r#"module dut(input bit a,b);
            Env: restrict property (@(posedge b) (always s_eventually ({justice})) or (s_eventually always ({suffix})));
            Goal: assert property (@(posedge a) s_eventually 1'b0); endmodule"#)).unwrap();
        let second = if justice == suffix { "ap1" } else { "ap2" };
        let reduction=json!({"target":"G F ap0","assumptions":"True","clock_assumptions":[{"clock":"posedge b","assumptions":format!("(G F ap1) | (F G {second})")}]}).to_string();
        let proof=ANY_LOOP.replace(r#",vig_clause="clause-001",vig_prefix="Step,Step,Step,Step",vig_cycle="Step,Step,Step,Step""#, "");
        let (_, proved) = replay_file(&case, &reduction, &proof);
        assert_eq!(proved["property_proved"], !refuted, "{proved}");
        let (_, report) = replay_file(&case, &reduction, ANY_LOOP);
        assert_eq!(report["property_refuted"], refuted, "{report}");
    }
}

#[test]
fn shared_disable_pulse_survives_the_target_edge_for_the_other_clock() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    // At rising edges disable pulses across NBA commit, but is false by
    // Observed. That edge clears pos_seen, not neg_seen. Only cancellation
    // can satisfy the falling-edge premise when ack remains low forever.
    let rtl = r#"module dut(input bit clk); bit saved; wire ack=0;
        always @(posedge clk or negedge clk) saved <= clk;
        Neg: assume property (@(negedge clk) disable iff (clk && !saved) s_eventually ack);
        Pos: assume property (@(posedge clk) disable iff (clk && !saved) s_eventually ack);
        Goal: assert property (@(posedge clk) s_eventually ack); endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"G F (!pos_wait | cancel0_since | ap0)",
        "histories":[{"name":"pos_wait","initial":false,"update":"!ap0 & (!cancel0_now | (pos_wait & !cancel0_since))"}],
        "clock_assumptions":[{"clock":"negedge clk","assumptions":"G F (!neg_wait | cancel1_since | ap1)",
        "histories":[{"name":"neg_wait","initial":false,"update":"!ap1 & (!cancel1_now | (neg_wait & !cancel1_since))"}]}]}"#;
    let graph=ANY_LOOP.replace("vig_cycle=\"Step,Step,Step,Step\"","vig_cycle=\"Capture,Step,Step,Step\"").replace("endmodule",r#"
        (* vig_observe="cancel_history",vig_of="cancel0_since" *) bit pos_seen;
        (* vig_observe="cancel_history",vig_of="cancel1_since" *) bit neg_seen;
        (* vig_edge,vig_from="All",vig_to="All" *) property Capture; clk && !pos_seen && neg_seen; endproperty endmodule"#);
    for (design, refuted) in [
        (rtl.to_string(), true),
        (rtl.replace("saved <= clk", "saved <= 1"), false),
    ] {
        fs::write(dir.path().join("dut.sv"), design).unwrap();
        let (_, report) = replay_file(&case, reduction, &graph);
        assert_eq!(report["property_refuted"], refuted, "{report}");
    }
}

#[test]
fn procedural_starts_and_sampled_operands_bind_separately_on_three_edges() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(
        &case,
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "a", progress = true }, { signal = "b", progress = true }]
"#,
    )
    .unwrap();
    // Reverse certificate order deliberately. The unconditional target fires
    // even when neither procedural premise is reached on its own edge.
    let domain = |clock, ap, start, cell| {
        json!({"clock":clock,"assumptions":format!("G F (!{cell} | {ap})"),
        "histories":[{"name":cell,"initial":false,"update":format!("({start} | {cell}) & !{ap}")}]})
    };
    let reduction=json!({"target":"G F (!waiting | ap0)","histories":[{"name":"waiting","initial":false,"update":"(start0 | waiting) & !ap0"}],"assumptions":"True",
        "clock_assumptions":[domain("posedge b","ap2","start2","wb"),domain("negedge a","ap1","start1","wa")]}).to_string();
    let proof = ANY_LOOP.replace(
        "module P;",
        r#"module P;
        (* vig_observe="sampled_operand", vig_of="ap1" *) logic [1:0] prev_a;
        (* vig_observe="sampled_operand", vig_of="ap2" *) logic [1:0] prev_b;"#,
    );
    for (ea, eb, refuted) in [(0, 0, true), (1, 0, false), (0, 1, false)] {
        fs::write(
            dir.path().join("dut.sv"),
            format!(
                r#"module dut(input bit a,b); logic [1:0] d=0;
            always @(negedge a) if ({ea}) E1: assume property (s_eventually $changed(d));
            always @(posedge b) if ({eb}) E2: assume property (s_eventually $changed(d));
            always @(posedge a) Goal: assert property (s_eventually 1'b0); endmodule"#
            ),
        )
        .unwrap();
        let (_, report) = replay_file(&case, &reduction, &proof);
        assert_eq!(report["property_refuted"], refuted, "{report}");
        assert_eq!(
            report["cross_clock_temporal_assumptions"][1]["atoms"][0]["graph_history"]["vig_of"],
            "ap2"
        );
    }
}

#[test]
#[ignore = "set VIGIL_ABR_SAMPLER_MANIFEST and run with --release --ignored"]
fn abr_sampler_probe_reaches_progress_check_after_unpacked_history() {
    let case =
        std::path::PathBuf::from(std::env::var_os("VIGIL_ABR_SAMPLER_MANIFEST").expect(
            "set VIGIL_ABR_SAMPLER_MANIFEST to the external abr_sampler vigil.toml manifest",
        ));
    let probe = fs::read_to_string(case.with_file_name("transition_probe.sva")).unwrap();
    let (proved, report) = replay_file(
        &case,
        include_str!("fixtures/abr_sampler_reduction.json"),
        &probe,
    );
    assert_eq!(report["check"]["reduction_validated"], true);
    assert_eq!(report["rtl"]["coverage"], "Proven", "{report}");
    // Universe and its self-loop cover RTL, but are not a liveness certificate.
    assert!(!proved);
    assert_eq!(
        report["rtl"]["obligations"][0]["obligation"],
        "missing_rank_for_scc"
    );
}

#[test]
fn array_history_links_lasso_frames_without_exposing_an_integral_alias() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(dir.path().join("dut.sv"), "module dut(input bit clk, input logic a[5]); Goal: assert property (@(posedge clk) s_eventually $changed(a)); endmodule").unwrap();
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let (_, report) = replay_file(&case, reduction, ANY_LOOP);
    assert_eq!(report["property_refuted"], true, "{report}");
    assert_eq!(report["atoms"][0]["graph_histories"], json!([]));
    assert_eq!(
        report["rtl"]["obligations"][0]["frames"]
            .as_array()
            .unwrap()
            .len(),
        8
    );
    let graph = ANY_LOOP.replace(
        "module P;",
        r#"module P; (* vig_observe="sampled_operand",vig_of="ap0" *) logic [4:0] prev;"#,
    );
    let bad = replay_output(&case, reduction, &graph);
    assert!(String::from_utf8_lossy(&bad.stderr).contains("cannot alias unpacked storage"));
}

// Both waits are reachable on one recurrent graph component before restricting
// to the rank plateau. Include all self-loops (also on non-sampling steps).
const TWO_WAIT_GRAPH: &str = r#"(* vig_target="Goal" *) module P;
    (* vig_node,vig_initial *) property WaitGnt; phase==0; endproperty
    (* vig_node *) property WaitRsp; phase==1; endproperty
    (* vig_node *) property Done; phase==2; endproperty
    (* vig_edge,vig_from="WaitGnt",vig_to="WaitGnt" *) property GG; 1'b1; endproperty
    (* vig_edge,vig_from="WaitGnt",vig_to="WaitRsp" *) property GR; 1'b1; endproperty
    (* vig_edge,vig_from="WaitRsp",vig_to="WaitRsp" *) property RR; 1'b1; endproperty
    (* vig_edge,vig_from="WaitRsp",vig_to="WaitGnt" *) property RG; 1'b1; endproperty
    (* vig_edge,vig_from="WaitRsp",vig_to="Done" *) property RD; 1'b1; endproperty
    (* vig_edge,vig_from="Done",vig_to="Done" *) property DD; 1'b1; endproperty
    (* vig_rank,vig_region="WaitGnt,WaitRsp" *) property Progress; rounds; endproperty
"#;
const PHASE_PART: &str =
    r#"(* vig_rank_part,vig_on="Progress" *) property Stage; 2'd1-phase; endproperty"#;

fn two_wait_proof(parts: &str, stalled: bool, streett: bool) -> (bool, Value) {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    let (grant, response, assumptions) = if streett {
        (
            "(s_eventually always away_gnt) or (always s_eventually gnt)",
            "(s_eventually always away_rsp) or (always s_eventually rsp)",
            "(F G ap1 | G F ap2) & (F G ap3 | G F ap4)",
        )
    } else {
        ("s_eventually gnt", "s_eventually rsp", "G F ap1 & G F ap2")
    };
    let update = if stalled {
        "phase<=0;"
    } else {
        "if (rounds==0) phase<=2; else begin rounds<=rounds-1'b1; phase<=0; end"
    };
    let rtl = format!(
        "module dut(input bit clk,gnt,rsp);
        bit [1:0] phase=0, rounds=3;
        wire away_gnt = phase!=0, away_rsp = phase!=1;
        always_ff @(posedge clk)
          if (phase==0 && gnt) phase<=1;
          else if (phase==1 && rsp) begin {update} end
        Goal: assert property (@(posedge clk) s_eventually (phase==2));
        Grant: assume property (@(posedge clk) {grant});
        Response: assume property (@(posedge clk) {response}); endmodule"
    );
    fs::write(dir.path().join("dut.sv"), rtl).unwrap();
    replay_file(
        &case,
        &json!({"target":"G F ap0", "assumptions":assumptions}).to_string(),
        &format!("{TWO_WAIT_GRAPH}{parts} endmodule"),
    )
}

fn equal_rank_children(report: &Value) -> &[Value] {
    let parent = report["rtl"]["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|o| o["scc"] == json!(["WaitGnt", "WaitRsp"]))
        .unwrap_or_else(|| panic!("{report}"));
    assert!(parent["activations"].is_null());
    let rank = &parent["equal_rank"][0];
    assert_eq!(rank["rank"], "Progress", "{report}");
    assert_eq!(rank["nonincreasing"], "Unsat");
    rank["equal_rank_components"].as_array().unwrap()
}

#[test]
fn equal_rank_tuple_separates_waits_with_distinct_justice() {
    check_separate_waits(PHASE_PART, false);
}

#[test]
fn equal_rank_scalar_allows_an_acyclic_plateau_edge() {
    check_separate_waits("", false);
}

#[test]
fn equal_rank_waits_use_local_streett_fairness() {
    check_separate_waits(PHASE_PART, true);
}

fn check_separate_waits(parts: &str, streett: bool) {
    let (ok, report) = two_wait_proof(parts, false, streett);
    assert!(ok && report["property_proved"] == true, "{report}");
    let children = equal_rank_children(&report);
    assert_eq!(children.len(), 2);
    for (node, justice) in [("WaitGnt", "ap1"), ("WaitRsp", "ap2")] {
        let reason = children.iter().find(|c| c["scc"] == json!([node])).unwrap()["proved_by"]
            .as_str()
            .unwrap();
        assert!(
            reason.contains(if streett { "Streett" } else { justice })
                && reason.contains("excluded"),
            "{reason}"
        );
    }
}

#[test]
fn equal_rank_fair_cycle_cannot_be_excluded() {
    // Constant secondary part also exercises the multi-component SAT diagnostic.
    let (ok, report) = two_wait_proof(&PHASE_PART.replace("2'd1-phase", "2'd0"), true, false);
    assert!(
        !ok && report["property_proved"] == false && report["property_refuted"] == false,
        "{report}"
    );
    let children = equal_rank_children(&report);
    assert_eq!(children.len(), 1);
    assert_eq!(children[0]["scc"], json!(["WaitGnt", "WaitRsp"]));
    assert!(children[0]["proved_by"].is_null());
    // Stabilized rank is skipped on its own equal-rank suffix; the multi-component
    // SAT diagnostic is reported on the parent SCC where direct descent failed.
    assert!(children[0]["local_steps_reachability_unchecked"].is_null());
    let step = &report["rtl"]["obligations"][0]["local_steps_reachability_unchecked"][0]["step"];
    assert_eq!(
        step["rank_components"][0],
        json!({"name":"Progress","pre":step["rank_pre"],"post":step["rank_post"]})
    );
    assert_eq!(
        step["rank_components"][1],
        json!({"name":"Stage","pre":"00","post":"00"})
    );
    assert_eq!(
        report["rtl"]["obligations"][0]["equal_rank"][0]["obligation"],
        "equal_rank_recurrence"
    );
}

#[test]
fn equal_rank_restriction_requires_global_nonincrease() {
    // Dropping both cross-edges would exclude the two singleton waits. But
    // Stage increases on the return edge, so a fair run need never stabilize.
    let (ok, report) = two_wait_proof(PHASE_PART, true, false);
    assert!(
        !ok && report["property_proved"] == false && report["property_refuted"] == false,
        "{report}"
    );
    let obligation = &report["rtl"]["obligations"][0];
    assert_eq!(obligation["scc"], json!(["WaitGnt", "WaitRsp"]));
    assert!(obligation["equal_rank"].is_null());
}

#[test]
fn joint_activation_uses_one_tuple_descent_level() {
    let activation = r#"(* vig_activation,vig_on="Progress" *) property Advance;
        (phase==1 && rsp) || (phase==0 && gnt); endproperty"#;
    // The response can reset Stage upwards because rounds drops. The grant
    // changes Stage only. Both sampled events must decrease the same tuple.
    let (ok, report) = two_wait_proof(&format!("{PHASE_PART}{activation}"), false, false);
    assert!(ok && report["property_proved"] == true, "{report}");
    let parent = &report["rtl"]["obligations"][0];
    assert!(parent["equal_rank"].is_null());
    let a = &parent["activations"][0];
    assert_eq!(a["order_violation"], "Unsat");
    let children = a["inactive_components"].as_array().unwrap();
    assert_eq!(children.len(), 2);
    assert!(
        children
            .iter()
            .all(|c| c["activations"].is_null() && c["proved_by"].is_string())
    );
}

#[test]
fn constant_and_many_nonincreasing_ranks_stay_bounded() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        "module dut(input bit clk, a);
        bit [19:0] stall = 20'hfffff;
        always_ff @(posedge clk) if (a) stall <= stall >> 1;
        Goal: assert property (@(posedge clk) s_eventually a); endmodule",
    )
    .unwrap();
    let mut ranks = String::from(
        r#"(* vig_rank,vig_region="Any" *) property ConstZero; 1'b0; endproperty
           (* vig_rank,vig_region="Any" *) property ConstOne; 1'b1; endproperty"#,
    );
    for i in 0..20 {
        ranks.push_str(&format!(
            "\n(* vig_rank,vig_region=\"Any\" *) property R{i}; stall[{i}]; endproperty"
        ));
    }
    let proof = format!(
        r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property Step; 1'b1; endproperty
        {ranks} endmodule"#
    );
    let (ok, report) = replay_file(
        &case,
        r#"{"target":"G F ap0","assumptions":"True"}"#,
        &proof,
    );
    assert!(!ok && report["property_proved"] == false, "{report}");
    // ConstZero/ConstOne are trivially equal and skipped; recursion terminates cleanly.
    assert_eq!(
        report["rtl"]["obligations"][0]["equal_rank"][0]["rank"],
        "R0"
    );
}

#[test]
fn unused_rank_past_does_not_constrain_witness_lasso() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        "module dut(input bit clk, a);
        logic q = 1'b1;
        always_ff @(posedge clk) q <= !q;
        Goal: assert property (@(posedge clk) s_eventually a); endmodule",
    )
    .unwrap();
    // An 8-step (2-cycle) 0-prefix loop closes q (1 -> 0 -> 1). An unused rank part
    // referencing $past(q, 2, ...) whose default differs from q's initial value must
    // not inject extra history cells into a witness route.
    let witness = r#"(* vig_target="Goal", vig_clause="clause-001", vig_cycle="Step,Step,Step,Step,Step,Step,Step,Step" *) module P;
        (* vig_node,vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property Step; 1'b1; endproperty
        (* vig_rank,vig_region="Any" *) property Unused; q; endproperty
        (* vig_rank_part,vig_on="Unused" *) property PastPart; $past(q, 2, 1'b1, @(posedge clk)); endproperty
    endmodule"#;
    let (_, report) = replay_file(
        &case,
        r#"{"target":"G F ap0","assumptions":"True"}"#,
        witness,
    );
    assert_eq!(report["property_refuted"], true, "{report}");
}

#[test]
fn initial_urandom_works_with_activated_rank() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(
        dir.path().join("dut.sv"),
        "module dut(input bit clk, step);
        bit [31:0] seed;
        bit [1:0] cnt = 2'd2;
        initial seed = $urandom;
        always_ff @(posedge clk) if (step && cnt != 0) cnt <= cnt - 2'd1;
        Goal: assert property (@(posedge clk) s_eventually (cnt == 0));
        Fair: assume property (@(posedge clk) s_eventually step); endmodule",
    )
    .unwrap();
    let proof = r#"(* vig_target="Goal" *) module P;
        (* vig_node,vig_initial *) property Wait; cnt != 0; endproperty
        (* vig_node *) property Done; cnt == 0; endproperty
        (* vig_edge,vig_from="Wait",vig_to="Wait" *) property WW; 1'b1; endproperty
        (* vig_edge,vig_from="Wait",vig_to="Done" *) property WD; 1'b1; endproperty
        (* vig_edge,vig_from="Done",vig_to="Done" *) property DD; 1'b1; endproperty
        (* vig_rank,vig_region="Wait" *) property Rem; cnt; endproperty
        (* vig_activation,vig_on="Rem" *) property Tick; step; endproperty
    endmodule"#;
    let (ok, report) = replay_file(
        &case,
        r#"{"target":"G F ap0","assumptions":"G F ap1"}"#,
        proof,
    );
    assert!(ok && report["property_proved"] == true, "{report}");
}

fn small_liveness_case(dir: &std::path::Path, rtl: &str) -> std::path::PathBuf {
    let case = dir.join("vigil.toml");
    fs::write(&case, DUT_MANIFEST).unwrap();
    fs::write(dir.join("dut.sv"), rtl).unwrap();
    case
}

#[test]
fn local_node_and_rank_lemmas_override_global_facts() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk);
        bit a=0, b=0; bit [1:0] left=2;
        always_ff @(posedge clk) begin a<=a; b<=b; if (b) left<=left+1'b1; else if (left!=0) left<=left-1'b1; end
        Goal: assert property (@(posedge clk) s_eventually (left==0)); endmodule"#,
    );
    let graph = r#"(* vig_target="Goal",vig_using="L1" *) module P;
        (* vig_node,vig_initial,vig_using="L2" *) property N; 1'b1; endproperty
        (* vig_node *) property M; 1'b1; endproperty
        (* vig_edge,vig_from="N",vig_to="N" *) property E; !b; endproperty
        (* vig_edge,vig_from="M",vig_to="M" *) property F; !a; endproperty
        (* vig_lemma *) property L1; !a; endproperty
        (* vig_lemma *) property L2; !b; endproperty
        (* vig_rank,vig_using="L2",vig_region="N" *) property Count; left; endproperty endmodule"#;
    let run = |g: &str| replay_file(&case, r#"{"target":"G F ap0","assumptions":"True"}"#, g).1;
    let positive = run(graph);
    assert_eq!(positive["property_proved"], true, "{positive}");
    for (attr, replace, failed, passed) in [
        ("vig_initial,vig_using=\"L2\"", "vig_initial", "N", "M"),
        ("vig_node *)", "vig_node,vig_using=\"\" *)", "M", "N"),
    ] {
        let r = run(&graph.replace(attr, replace));
        assert_eq!(r["rtl"]["coverage"], "CoverageFailed", "{r}");
        for (node, outcome) in [(failed, "counterexample"), (passed, "proved")] {
            assert!(
                r["rtl"]["obligations"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|o| o["check"] == format!("{node} successor coverage")
                        && o["outcome"] == outcome),
                "{r}"
            );
        }
    }
    // The rank must not inherit the node's L2. Remove the guard that also implies it.
    let rank = graph.replace("E; !b;", "E; 1'b1;");
    assert_eq!(run(&rank)["property_proved"], true);
    let empty = run(&rank.replace("vig_rank,vig_using=\"L2\"", "vig_rank,vig_using=\"\""));
    assert_eq!(empty["rtl"]["coverage"], "Proven");
    assert_eq!(empty["property_proved"], false, "{empty}");
}

#[test]
fn checkpointed_prefix_links_array_state_and_requires_each_extension() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk);
        bit mem[2]; always_ff @(posedge clk) mem[0]<=mem[0];
        Goal: assert property (@(posedge clk) s_eventually mem[0]); endmodule"#,
    );
    let graph = r#"(* vig_target="Goal",vig_clause="clause-001",vig_prefix="E0;E1;E2",vig_cycle="Loop,Loop,Loop,Loop" *) module P;
        (* vig_node,vig_initial *) property N; !mem[0]; endproperty
        (* vig_node *) property C1; !mem[0]; endproperty
        (* vig_node,vig_precheck="control_first" *) property C2; !mem[0]; endproperty
        (* vig_edge,vig_from="N",vig_to="C1" *) property E0; 1'b1; endproperty
        (* vig_edge,vig_from="C1",vig_to="C2" *) property E1; !mem[0]; endproperty
        (* vig_edge,vig_from="C2",vig_to="C2" *) property E2; 1'b1; endproperty
        (* vig_edge,vig_from="C2",vig_to="C2" *) property Loop; 1'b1; endproperty endmodule"#;
    let run = |g: &str, refuted: bool, kind: &str, expect: &[(&str, &str)]| {
        let queries = tempfile::tempdir().unwrap();
        let output = replay_output_with_args(
            &case,
            r#"{"target":"G F ap0","assumptions":"True"}"#,
            g,
            &["--smt-dir", queries.path().to_str().unwrap()],
        );
        let r: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(r["property_refuted"], refuted, "{r}");
        let o = &r["rtl"]["obligations"][0];
        assert_eq!(o["kind"], kind, "{r}");
        let checks = o["checks"].as_array().unwrap();
        assert_eq!(checks.len(), expect.len(), "{r}");
        if refuted || checks.len() == 1 {
            assert!(checks.iter().all(|c| c.get("reached_state").is_none() && c.get("bad_entry_state").is_none()), "{r}");
        } else {
            let last = checks.last().unwrap();
            // The bad-entry projection is in the decision. Only the distinct
            // (quantifier-free) reached-state prefix needs a diagnostic solve.
            let smt = fs::read_to_string(last["smt2"].as_str().unwrap()).unwrap();
            assert!(smt.contains("; observation 0:"));
            let models: Vec<_> = fs::read_dir(queries.path())
                .unwrap()
                .map(Result::unwrap)
                .filter(|e| {
                    e.file_name()
                        .to_string_lossy()
                        .starts_with("checkpoint-model-")
                })
                .collect();
            assert_eq!(models.len(), 1);
            assert!(
                !fs::read_to_string(models[0].path())
                    .unwrap()
                    .contains("(forall")
            );
            assert_eq!(
                checks[0]["reached_state"]["signals"]["dut.mem[0]"], "0",
                "{r}"
            );
            // The one-step lasso fails clock closure even with mem[0]=0;
            // all other failures admit the unreachable mem[0]=1.
            let expected = if last["kind"] == "checkpoint_lasso" {
                "0"
            } else {
                "1"
            };
            assert_eq!(
                last["bad_entry_state"]["signals"]["dut.mem[0]"], expected,
                "{r}"
            );
        }
        for (i, (c, (kind, status))) in checks.iter().zip(expect).enumerate() {
            assert_eq!(c["kind"], *kind, "{r}");
            assert_eq!(c["status"], *status, "{r}");
            if *kind != "region_without_bad_round" {
                assert_eq!(c["segment"], i);
            }
        }
    };
    let concrete = "checkpointed_lasso";
    let first = ("prefix_entry", "Sat");
    let mid = ("prefix_segment", "Unsat");
    run(
        graph,
        true,
        concrete,
        &[first, mid, ("checkpoint_lasso", "Unsat")],
    );
    let recurrent = graph
        .replace("vig_cycle=", "vig_recurrent=\"C2\",vig_cycle=")
        .replace("E0;E1;E2", "E0;E1,E2");
    run(
        &recurrent,
        true,
        "recurrent_region",
        &[
            first,
            ("region_entry", "Unsat"),
            ("region_without_bad_round", "Unsat"),
        ],
    );
    run(
        &graph
            .replace("N; !mem[0];", "N; mem[0];")
            .replace("C1; !mem[0];", "C1; mem[0];"),
        false,
        concrete,
        &[("prefix_entry", "Unsat")],
    );
    run(
        &graph.replace("C1; !mem[0];", "C1; 1'b1;"),
        false,
        concrete,
        &[first, ("prefix_segment", "Sat")],
    );
    run(
        &graph.replace("Loop,Loop,Loop,Loop", "Loop"),
        false,
        concrete,
        &[first, mid, ("checkpoint_lasso", "Sat")],
    );
    run(
        &recurrent.replace("C1; !mem[0];", "C1; 1'b1;"),
        false,
        "recurrent_region",
        &[first, ("region_entry", "Sat")],
    );
    run(
        &recurrent
            .replace("C2; !mem[0];", "C2; 1'b1;")
            .replace("Loop; 1'b1;", "Loop; !mem[0];"),
        false,
        "recurrent_region",
        &[
            first,
            ("region_entry", "Unsat"),
            ("region_without_bad_round", "Sat"),
        ],
    );
    // The source checkpoint admits either ghost value; only the initial
    // prefix constrains the reached ghost. No whole memory is observed.
    let ghost = graph
        .replace(
            "module P;",
            r#"module P;
        (* vig_ghost *) bit marker;
        (* vig_ghost_init,vig_on="marker" *) property Init; 1'b0; endproperty
        (* vig_ghost_next,vig_on="marker" *) property Hold; marker; endproperty"#,
        )
        .replace("E1; !mem[0];", "E1; !marker;");
    let r = replay_file(
        &case,
        r#"{"target":"G F ap0","assumptions":"True"}"#,
        &ghost,
    )
    .1;
    let checks = &r["rtl"]["obligations"][0]["checks"];
    assert_eq!(
        checks[0]["reached_state"]["proof_observations"]["marker"], "0",
        "{r}"
    );
    assert_eq!(
        checks[1]["bad_entry_state"]["proof_observations"]["marker"], "1",
        "{r}"
    );
}

#[test]
fn lasso_closes_only_the_recurrent_counter_cone() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk);
        bit q=0; bit [31:0] count=0; bit [319:0] lanes[2];
        always_ff @(posedge clk) begin
            q <= q; count <= count + 1'b1;
            lanes[0] <= lanes[1]; lanes[1] <= lanes[0] + 1'b1;
        end
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let graph = r#"(* vig_target="Goal",vig_clause="clause-001",vig_prefix="First;More",vig_cycle="Loop,Loop,Loop,Loop" *) module P;
        (* vig_node,vig_initial *) property N; !q; endproperty
        (* vig_node *) property C; !q; endproperty
        (* vig_edge,vig_from="N",vig_to="C" *) property First; 1'b1; endproperty
        (* vig_edge,vig_from="C",vig_to="C" *) property More; 1'b1; endproperty
        (* vig_edge,vig_from="C",vig_to="C" *) property Loop; 1'b1; endproperty endmodule"#;
    for (sep, kind) in [(",", "concrete_lasso"), (";", "checkpointed_lasso")] {
        let graph = graph.replace("First;More", &format!("First{sep}More"));
        for guarded in [false, true] {
            let graph = if guarded {
                graph.replace("Loop; 1'b1;", "Loop; count < 10;")
            } else {
                graph.clone()
            };
            let r = replay_file(
                &case,
                r#"{"target":"G F ap0","assumptions":"True"}"#,
                &graph,
            )
            .1;
            let o = &r["rtl"]["obligations"][0];
            assert_eq!(o["kind"], kind, "{r}");
            assert_eq!(r["property_refuted"], !guarded, "{r}");
            if !guarded && kind == "concrete_lasso" {
                let frames = o["frames"].as_array().unwrap();
                assert_eq!(frames.len(), 6, "{r}");
                let counter = |i: usize| {
                    u32::from_str_radix(frames[i]["signals"]["dut.count"].as_str().unwrap(), 2)
                        .unwrap()
                };
                let exit_count = counter(5) + u32::from(frames[5]["sample"] == true);
                assert!(exit_count > counter(2), "counter unexpectedly repeats: {r}");
            }
        }
    }
}

#[test]
fn unpacked_ghost_helper_updates_every_lane_on_samples() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk);
        bit [1:0] left=3;
        always_ff @(posedge clk) if (left != 0) left <= left - 1'b1;
        Goal: assert property (@(posedge clk) s_eventually (left == 0)); endmodule"#,
    );
    let graph = r#"(* vig_target="Goal",vig_using="Tracks" *) module P;
        typedef logic [1:0] slots_t [0:3];
        (* vig_ghost *) logic [1:0] g_slot [0:3];
        function automatic slots_t advance(input slots_t cur, input bit go);
            slots_t nxt = cur;
            for (int i=0; i<4; i++) if (go) nxt[i] = cur[i] + 1'b1;
            return nxt;
        endfunction
        (* vig_ghost_init,vig_on="g_slot" *) property Init; '{default: 2'd0}; endproperty
        (* vig_ghost_next,vig_on="g_slot" *) property NextSlots; advance(g_slot, left!=0); endproperty
        (* vig_lemma *) property Tracks;
            g_slot[0] == ~left && g_slot[1] == ~left && g_slot[2] == ~left && g_slot[3] == ~left;
        endproperty
        (* vig_node,vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property Stay; 1'b1; endproperty
        (* vig_rank,vig_region="Any" *) property Drain; ~g_slot[3]; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let (ok, r) = replay_file(&case, reduction, graph);
    assert!(ok && r["property_proved"] == true, "{r}");
    // Updating on every global step instead double-counts the clock stutters.
    let (_, r) = replay_file(
        &case,
        reduction,
        &graph.replace("vig_ghost *)", "vig_ghost,vig_step=\"global\" *)"),
    );
    assert_eq!(r["rtl"]["coverage"], "LemmaFailed", "{r}");
}

#[test]
fn ghost_lasso_links_every_boundary_and_coerces_unknowns_without_filtering_rtl() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk);
        logic [3:0] word=4'bxz10;
        always_ff @(posedge clk) word<=word;
        Goal: assert property (@(posedge clk) s_eventually !$isunknown(word)); endmodule"#,
    );
    let graph = r#"(* vig_target="Goal",vig_clause="clause-001",vig_prefix="First;More",vig_cycle="Loop,Loop,Loop,Loop" *) module P;
        (* vig_ghost *) bit [3:0] g;
        (* vig_ghost_init,vig_on="g" *) property I; word; endproperty
        (* vig_ghost_next,vig_on="g" *) property N; g; endproperty
        (* vig_node,vig_initial *) property Start; 1'b1; endproperty
        (* vig_node *) property Checkpoint; g==4'd2 && $isunknown(word); endproperty
        (* vig_node *) property End; 1'b1; endproperty
        (* vig_edge,vig_from="Start",vig_to="Checkpoint" *) property First; 1'b1; endproperty
        (* vig_edge,vig_from="Checkpoint",vig_to="End" *) property More; 1'b1; endproperty
        (* vig_edge,vig_from="End",vig_to="End" *) property Loop; g==4'd2; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    for (prefix, kind) in [
        ("First,More", "concrete_lasso"),
        ("First;More", "checkpointed_lasso"),
    ] {
        let graph = graph.replace("First;More", prefix);
        for (predicate, refuted) in [("g==4'd2", true), ("g==4'd3", false)] {
            let graph = graph.replace("Loop; g==4'd2", &format!("Loop; {predicate}"));
            let (_, r) = replay_file(&case, reduction, &graph);
            assert_eq!(r["rtl"]["obligations"][0]["kind"], kind, "{r}");
            assert_eq!(r["property_refuted"], refuted, "{r}");
            assert_eq!(r["property_proved"], false, "{r}");
        }
        // Every guard can hold on the four sampled frames, but this relevant
        // modulo-16 counter cannot close a four-global-step cycle.
        let open = graph
            .replace("vig_ghost *)", "vig_ghost,vig_step=\"global\" *)")
            .replace("N; g;", "N; g+1'b1;")
            .replace("Checkpoint; g==4'd2", "Checkpoint; g==4'd3")
            .replace("Loop; g==4'd2", "Loop; g<4'd15");
        let (_, r) = replay_file(&case, reduction, &open);
        assert_eq!(r["property_refuted"], false, "{r}");
    }
}

#[test]
fn packed_ghost_proves_response_in_shared_linked_fifos() {
    let dir = tempfile::tempdir().unwrap();
    // Three circular lists share four slots: list 0 is free, lists 1 and 2
    // are FIFOs. A transfer removes a source head and appends it at the
    // destination tail. Requests choose either FIFO during the fill phases.
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk, req, which);
        bit [1:0] phase=0;
        bit [1:0] next_ptr[4]='{2'd1,2'd2,2'd3,2'd0};
        bit [2:0][1:0] head='0, tail=6'd3;
        bit [2:0][2:0] count=9'd4;
        bit [2:0] valid=1;
        bit [3:0] tag0=0;
        wire [1:0] src = phase<2 ? 0 : phase==2 ? 2 : 1;
        wire [1:0] dst = phase<2 ? (which ? 2 : 1) : 0;
        wire [1:0] slot = head[src];
        wire move_slot = valid[src] && (phase>=2 || (req && count[dst]<4));
        wire push_fifo0 = move_slot && dst==1;
        wire pop_valid0 = move_slot && src==1 && tag0[slot];
        always_ff @(posedge clk) begin
            phase <= phase+1'b1;
            if (move_slot) begin
                count[src] <= count[src]-1'b1;
                count[dst] <= count[dst]+1'b1;
                valid[src] <= head[src]!=tail[src];
                head[src] <= next_ptr[slot];
                valid[dst] <= 1;
                tail[dst] <= slot;
                if (!valid[dst]) head[dst] <= slot;
                tag0[slot] <= dst==1;
                for (int i=0;i<4;i++) begin
                    if (i==slot) next_ptr[i] <= valid[dst] ? head[dst] : slot;
                    else if (valid[dst] && i==tail[dst]) next_ptr[i] <= slot;
                    else if (i==tail[src]) next_ptr[i] <= next_ptr[slot];
                end
            end
        end
        Goal: assert property (@(posedge clk) push_fifo0 |-> s_eventually pop_valid0);
        endmodule"#,
    );
    let mut graph = String::from(
        r#"(* vig_target="Goal",vig_using="Lists,Pending" *) module P;
        (* vig_observe="history",vig_of="pending" *) bit waiting;
        (* vig_ghost *) logic [3:0][1:0] g_owner;
        function automatic logic [3:0][1:0] owners(input logic [3:0][1:0] cur,
                input bit move_it, input bit [1:0] ptr, dest);
            logic [3:0][1:0] nxt;
            nxt = cur;
            if (move_it) nxt[ptr] = dest;
            return nxt;
        endfunction
        (* vig_ghost_init,vig_on="g_owner" *) property Init; '0; endproperty
        (* vig_ghost_next,vig_on="g_owner" *) property StepOwner; owners(g_owner,move_slot,slot,dst); endproperty
        (* vig_lemma *) property Lists; "#,
    );
    // Local inductive facts, not enumeration of the reachable configurations:
    // next is injective, preserves ownership, and each live tail links to its head.
    let mut facts = Vec::new();
    for i in 0..4 {
        facts.push(format!("(g_owner[next_ptr[{i}]] == g_owner[{i}])"));
        facts.push(format!("(tag0[{i}] == (g_owner[{i}] == 1))"));
        for j in 0..i {
            facts.push(format!("(next_ptr[{i}] != next_ptr[{j}])"));
        }
    }
    for i in 0..3 {
        facts.push(format!(
            "(!valid[{i}] || (g_owner[tail[{i}]] == {i} && next_ptr[tail[{i}]] == head[{i}]))"
        ));
    }
    graph.push_str(&facts.join(" && "));
    graph.push_str(
        r#"; endproperty
        (* vig_lemma,vig_using="Lists" *) property Pending; !waiting || valid[1]; endproperty
        (* vig_node,vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property Stay; 1'b1; endproperty
        (* vig_rank,vig_region="Any" *) property UntilService; 2'd3-phase; endproperty endmodule"#,
    );
    let reduction = r#"{"histories":[{"name":"pending","initial":false,"update":"(pending | ap0) & !ap1"}],"target":"G F (!pending | ap1)","assumptions":"True"}"#;
    let (ok, r) = replay_file(&case, reduction, &graph);
    assert!(ok && r["property_proved"] == true, "{r}");

    let (_, bad) = replay_file(
        &case,
        reduction,
        &graph.replace("nxt[ptr] = dest", "nxt[ptr] = 0"),
    );
    let failure = bad["rtl"]["obligations"]
        .as_array()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(failure["check"], "lemma Lists: preservation", "{bad}");
    let fields = failure["proof_observations"].as_array().unwrap();
    for frame in ["pre", "post"] {
        assert!(
            fields
                .iter()
                .any(|f| f["alias"] == "g_owner" && f["frame"] == frame),
            "{failure}"
        );
    }
}

#[test]
fn interval_clock_observations_bind_both_boundaries_in_lemmas_and_ranks() {
    let dir = tempfile::tempdir().unwrap();
    let case = small_liveness_case(
        dir.path(),
        r#"module dut(input bit clk, child);
        bit [1:0] count=2; always_ff @(posedge clk) if(count!=0) count<=count-1'b1;
        Goal: assert property (@(posedge clk) s_eventually (count==0)); endmodule"#,
    );
    fs::write(&case, r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk" }, { signal = "child", interval = { reference = "clk", min_edges = 1, max_edges = 2, initial_gap = 0 } }]
"#).unwrap();
    let graph = r#"(* vig_target="Goal",vig_using="Bounds" *) module P;
        (* vig_observe="clock_phase",vig_of="child" *) logic [1:0] phase;
        (* vig_observe="clock_gap",vig_of="child" *) bit [1:0] gap;
        (* vig_lemma *) property Bounds; phase[1] == child && gap <= 2; endproperty
        (* vig_node,vig_initial *) property All; 1'b1; endproperty
        (* vig_edge,vig_from="All",vig_to="All" *) property Loop; 1'b1; endproperty
        (* vig_rank,vig_region="All" *) property Distance; phase[1] == child && gap <= 2 ? count : 2'bxx; endproperty endmodule"#;
    let reduction = r#"{"target":"G F ap0","assumptions":"True"}"#;
    let (ok, report) = replay_file(&case, reduction, graph);
    assert!(ok && report["property_proved"] == true, "{report}");
    assert!(
        report["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["proved_by"] == "Distance decreases on target_sample"),
        "{report}"
    );
    assert_eq!(
        report["clock_observations"],
        json!([
        {"vig_observe":"clock_phase","vig_of":"clk","width":2},
        {"vig_observe":"clock_phase","vig_of":"child","width":2},
        {"vig_observe":"clock_gap","vig_of":"child","width":2,"max_edges":2}])
    );
    // Standalone abstraction has no liveness product to supply its bindings.
    let certificate = dir.path().join("graph.sva");
    fs::write(&certificate, graph).unwrap();
    let standalone = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(&case)
        .arg("--verify-abstraction")
        .arg("--certificate")
        .arg(certificate)
        .output()
        .unwrap();
    assert!(
        standalone.status.success(),
        "{} {}",
        String::from_utf8_lossy(&standalone.stdout),
        String::from_utf8_lossy(&standalone.stderr)
    );
    // Initial gap is exactly zero, but is not frozen there on subsequent steps.
    let (_, bad) = replay_file(&case, reduction, &graph.replace("gap <= 2;", "gap == 0;"));
    assert_eq!(
        bad["rtl"]["obligations"]
            .as_array()
            .unwrap()
            .last()
            .unwrap()["check"],
        "lemma Bounds: preservation",
        "{bad}"
    );
    for (from, to, error) in [
        (
            "bit [1:0] gap",
            "bit gap",
            "2-bit unsigned alias (max_edges=2)",
        ),
        (
            "logic [1:0] phase",
            "logic [2:0] phase",
            "2-bit unsigned alias",
        ),
        (
            "vig_of=\"child\" *) bit",
            "vig_of=\"clk\" *) bit",
            "requires an interval",
        ),
        (
            "vig_of=\"child\"",
            "vig_of=\"absent\"",
            "unknown configured clock",
        ),
    ] {
        let out = replay_output(&case, reduction, &graph.replace(from, to));
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(error), "{err}");
    }
}

#[test]
fn pending_disable_can_read_a_rate_input_but_not_mix_it_with_nba_writes() {
    let dir = tempfile::tempdir().unwrap();
    let case = dir.path().join("vigil.toml");
    fs::write(
        &case,
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk", rate_inputs = ["stop"] }]
"#,
    )
    .unwrap();
    let rtl = r#"module dut(input bit clk, req, stop);
        bit ack=1; always_ff @(posedge clk) ack <= 1;
        Goal: assert property (@(posedge clk) disable iff (stop) req |-> s_eventually ack); endmodule"#;
    let reduction = r#"{"histories":[{"name":"wait","initial":false,"update":"!ap1 & ((wait & !cancel0_since) | (ap0 & !cancel0_now))"}],"target":"G F (!wait | cancel0_since | ap1)","assumptions":"True"}"#;
    let graph = r#"(* vig_target="Goal",vig_using="Fixed" *) module P;
        (* vig_lemma *) property Fixed; ack; endproperty
        (* vig_node,vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge,vig_from="Any",vig_to="Any" *) property Loop; 1'b1; endproperty endmodule"#;
    fs::write(dir.path().join("dut.sv"), rtl).unwrap();
    let (ok, proof) = replay_file(&case, reduction, graph);
    assert!(ok && proof["property_proved"] == true, "{proof}");
    fs::write(
        dir.path().join("dut.sv"),
        rtl.replace("iff (stop)", "iff (stop ^ ack)"),
    )
    .unwrap();
    let out = replay_output(&case, reduction, graph);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && error.contains("disable condition mixes rate_input"),
        "{error}"
    );
}
