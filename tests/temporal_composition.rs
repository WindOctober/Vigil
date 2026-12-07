use serde_json::{Value, json};
use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Command};

#[test]
fn replay_temporal_leaves_on_one_word_not_their_local_ap_numbers() {
    let dir = tempfile::tempdir().unwrap();
    let path = |s: &str| dir.path().join(s);
    fs::write(
        path("vigil.toml"),
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal", "Other", "Edge", "Unmasked"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    fs::write(
        path("dut.sv"),
        r#"module dut(input bit clk,rst,c);
        bit a=1,b=1;
        always_ff @(posedge clk) begin a<=a; b<=b; end
        A: assert property (@(posedge clk) disable iff(rst) s_eventually a);
        B: assert property (@(posedge clk) disable iff(rst) s_eventually b);
        Goal: assert property (@(posedge clk) disable iff(rst)
            (s_eventually a) and (s_eventually b));
        Unmasked: assert property (@(posedge clk) s_eventually b);
        Edge: assert property (@(negedge clk) s_eventually b);
        Other: assert property (@(posedge clk) disable iff(rst) s_eventually c);
        endmodule"#,
    )
    .unwrap();
    // An aborted attempt may restart at every sample. Check this reduction
    // rather than treating rst as a permanently inactive input.
    fs::write(path("red.json"),r#"{"histories":[{"name":"wait","initial":false,"update":"(!cancel0_now & !ap0) | (wait & !cancel0_since & !ap0)"}],"target":"G F (!wait | cancel0_since | ap0)","assumptions":"True"}"#).unwrap();
    let graph = |name, pred| {
        format!(
            r#"(* vig_target="{name}" *) module P;
      (* vig_node,vig_initial *) property N; {pred}; endproperty
      (* vig_edge,vig_from="N",vig_to="N" *) property E; 1'b1; endproperty endmodule"#
        )
    };
    for (n, pred) in [("A", "a"), ("B", "b")] {
        fs::write(path(&format!("{n}.sva")), graph(n, pred)).unwrap();
    }
    let bundle = |names: &[&str]| json!({"lemmas":names.iter().map(|n|json!({"target":n,"reduction":"red.json","proof":format!("{n}.sva")})).collect::<Vec<_>>()});
    let run = |goal: &str, names: &[&str]| {
        fs::write(path("bundle.json"), bundle(names).to_string()).unwrap();
        Command::new(env!("CARGO_BIN_EXE_vigil"))
            .arg("--case")
            .arg(path("vigil.toml"))
            .args(["--logic-target", goal, "--check-composition"])
            .arg(path("bundle.json"))
            .output()
            .unwrap()
    };
    let report = |goal, names: &[&str]| {
        let out = run(goal, names);
        serde_json::from_slice::<Value>(&out.stdout)
            .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&out.stderr)))
    };
    assert_eq!(report("Goal", &["A", "B"])["property_proved"], true);
    for (goal, names) in [
        ("Goal", vec!["A"]),
        ("Other", vec!["B"]),
        ("Unmasked", vec!["B"]),
    ] {
        let r = report(goal, &names);
        assert_eq!(r["consequence"], "Sat", "{r}");
        assert_eq!(r["property_refuted"], false);
    }
    for (goal, names, why) in [("Goal", vec!["Goal"], "self"), ("Edge", vec!["A"], "clock")] {
        let out = run(goal, &names);
        assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains(why));
    }
    fs::write(path("B.sva"), graph("B", "!b")).unwrap();
    let failed = report("Goal", &["A", "B"]);
    assert_eq!(failed["lemmas"][1]["rtl"]["property_proved"], false);
    assert!(failed["consequence"].is_null());
    assert_eq!(failed["property_proved"], false);
    // An unconditional one-word implication remains sufficient. A counterword
    // cannot be checked against an independent clock by dropping that word.
    fs::write(path("B.sva"), graph("B", "b")).unwrap();
    let rtl = fs::read_to_string(path("dut.sv")).unwrap().replace(
        "endmodule",
        "Env: assume property (@(negedge clk) s_eventually c); endmodule",
    );
    fs::write(path("dut.sv"), rtl).unwrap();
    let mut reduction: Value =
        serde_json::from_slice(&fs::read(path("red.json")).unwrap()).unwrap();
    reduction["clock_assumptions"] = json!([{"clock":"negedge clk","assumptions":"G F ap1"}]);
    fs::write(path("red.json"), reduction.to_string()).unwrap();
    assert_eq!(report("Goal", &["A", "B"])["property_proved"], true);
    let out = run("Other", &["B"]);
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .contains("single-word consequence cannot apply cross-clock temporal premises")
    );
}

#[test]
fn a_proved_fairness_property_can_discharge_a_response_without_becoming_an_assumption() {
    let dir = tempfile::tempdir().unwrap();
    let path = |s: &str| dir.path().join(s);
    fs::write(
        path("vigil.toml"),
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Response"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    fs::write(
        path("dut.sv"),
        r#"module dut(input bit clk, request);
        bit tick=1, delivered=1;
        always_ff @(posedge clk) begin tick<=tick; delivered<=delivered; end
        Fair: assert property (@(posedge clk) s_eventually tick);
        Bridge: assert property (@(posedge clk) tick |-> delivered);
        Response: assert property (@(posedge clk) request |=> s_eventually delivered);
        endmodule"#,
    )
    .unwrap();
    fs::write(
        path("Fair.json"),
        r#"{"histories":[],"assumptions":"True","target":"G F ap0"}"#,
    )
    .unwrap();
    fs::write(path("Bridge.json"),r#"{"histories":[{"name":"good","initial":true,"update":"good & (!ap0 | ap1)"}],"assumptions":"True","target":"F G good"}"#).unwrap();
    for (name, pred) in [("Fair", "tick"), ("Bridge", "delivered")] {
        let observe = if name == "Bridge" {
            r#"(* vig_observe="history",vig_of="good" *) bit good;"#
        } else {
            ""
        };
        let pred = if name == "Bridge" {
            format!("({pred} && good)")
        } else {
            pred.into()
        };
        fs::write(
            path(&format!("{name}.sva")),
            format!(
                r#"(* vig_target="{name}" *) module P;
            {observe}
            (* vig_node,vig_initial *) property N; {pred}; endproperty
            (* vig_edge,vig_from="N",vig_to="N" *) property E; 1'b1; endproperty endmodule"#
            ),
        )
        .unwrap();
    }
    let check = |lemmas: &[&str]| {
        fs::write(
            path("bundle.json"),
            json!({"lemmas":lemmas.iter().map(|n|json!({
            "target":n,"reduction":format!("{n}.json"),"proof":format!("{n}.sva")
        })).collect::<Vec<_>>()})
            .to_string(),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
            .arg("--case")
            .arg(path("vigil.toml"))
            .arg("--check-composition")
            .arg(path("bundle.json"))
            .output()
            .unwrap();
        serde_json::from_slice::<Value>(&output.stdout)
            .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&output.stderr)))
    };
    for alone in ["Fair", "Bridge"] {
        let r = check(&[alone]);
        assert_eq!(r["consequence"], "Sat", "{r}");
        assert_eq!(r["property_refuted"], false);
    }
    let r = check(&["Fair", "Bridge"]);
    assert_eq!(r["property_proved"], true, "{r}");
}

fn two_counters(dir: &Path) {
    let path = |s: &str| dir.join(s);
    fs::write(
        path("vigil.toml"),
        r#"version = 1
design = { top = "dut", files = ["dut.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk" }]
"#,
    )
    .unwrap();
    // Unmodified RTL contains ONLY Goal; SubReady is declared in read-only lemmas.sva.
    fs::write(
        path("dut.sv"),
        r#"module dut(input bit clk);
        bit [1:0] sub_cnt = 2'd2;
        bit [1:0] main_cnt = 2'd2;
        wire sub_busy = (sub_cnt != 2'd0);
        wire done = (main_cnt == 2'd0);
        always_ff @(posedge clk) begin
            if (sub_cnt != 2'd0)
                sub_cnt <= sub_cnt - 2'd1;
            else
                sub_cnt <= 2'd2;
            if (!sub_busy && main_cnt != 2'd0)
                main_cnt <= main_cnt - 2'd1;
        end
        Goal: assert property (@(posedge clk) s_eventually done);
        endmodule"#,
    )
    .unwrap();
    fs::write(
        path("lemmas.sva"),
        r#"(* vig_scope = "dut" *)
        module AuxLemmas;
            (* vig_temporal_lemma *)
            property SubReady;
                @(posedge clk) s_eventually !sub_busy;
            endproperty
        endmodule"#,
    )
    .unwrap();
    // Leaf 1: SubReady = G F !sub_busy (ap0 is !sub_busy)
    fs::write(
        path("sub_red.json"),
        r#"{"histories":[],"assumptions":"True","target":"G F ap0"}"#,
    )
    .unwrap();
    fs::write(
        path("sub_proof.sva"),
        r#"(* vig_scope = "dut", vig_target = "SubReady" *)
        module SubProof;
            (* vig_node, vig_initial *) property All; 1'b1; endproperty
            (* vig_edge, vig_from = "All", vig_to = "All" *) property Step; 1'b1; endproperty
            (* vig_rank, vig_region = "All" *) property R; sub_cnt; endproperty
        endmodule"#,
    )
    .unwrap();
    // Goal using SubReady: assumptions = G F ap1 (!sub_busy), target = G F ap0 (done)
    fs::write(
        path("goal_red.json"),
        r#"{"histories":[],"assumptions":"G F ap1","target":"G F ap0"}"#,
    )
    .unwrap();
    fs::write(
        path("goal_proof.sva"),
        r#"(* vig_scope = "dut", vig_target = "Goal" *)
        module GoalProof;
            (* vig_node, vig_initial *) property All; 1'b1; endproperty
            (* vig_edge, vig_from = "All", vig_to = "All" *) property Step; 1'b1; endproperty
            (* vig_rank, vig_region = "All" *) property R; main_cnt; endproperty
        endmodule"#,
    )
    .unwrap();
}

#[test]
fn agent_declared_temporal_lemmas_and_sequential_cut_discharge_rtl_goal() {
    let dir = tempfile::tempdir().unwrap();
    let path = |s: &str| dir.path().join(s);
    two_counters(dir.path());
    // 1. Standalone --lemma-target check must never report property_proved=true.
    let lemma_out = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(path("vigil.toml"))
        .arg("--lemmas")
        .arg(path("lemmas.sva"))
        .args(["--lemma-target", "SubReady", "--check-reduction"])
        .arg(path("sub_red.json"))
        .arg("--check-proof")
        .arg(path("sub_proof.sva"))
        .output()
        .unwrap();
    assert!(
        lemma_out.status.success(),
        "{}",
        String::from_utf8_lossy(&lemma_out.stderr)
    );
    let lemma_json: Value = serde_json::from_slice(&lemma_out.stdout).unwrap();
    assert_eq!(lemma_json["property_proved"], false);
    assert_eq!(lemma_json["lemma_proved"], true);

    // 2. Conditional --assume-lemma check must never report property_proved=true.
    let cond_out = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(path("vigil.toml"))
        .arg("--lemmas")
        .arg(path("lemmas.sva"))
        .args([
            "--logic-target",
            "Goal",
            "--assume-lemma",
            "SubReady",
            "--check-reduction",
        ])
        .arg(path("goal_red.json"))
        .arg("--check-proof")
        .arg(path("goal_proof.sva"))
        .output()
        .unwrap();
    assert!(
        cond_out.status.success(),
        "{}",
        String::from_utf8_lossy(&cond_out.stderr)
    );
    let cond_json: Value = serde_json::from_slice(&cond_out.stdout).unwrap();
    assert_eq!(cond_json["conditional"], true);
    assert_eq!(cond_json["property_proved"], false);
    assert_eq!(cond_json["conditional_proved"], true);

    // 3. Full --check-composition replays SubReady and discharges Goal via sequential cut.
    fs::write(
        path("bundle.json"),
        json!({
            "lemmas_file": "lemmas.sva",
            "lemmas": [
                {"target": "SubReady", "reduction": "sub_red.json", "proof": "sub_proof.sva"}
            ],
            "goal": {
                "using": ["SubReady"],
                "reduction": "goal_red.json",
                "proof": "goal_proof.sva"
            }
        })
        .to_string(),
    )
    .unwrap();
    let comp_out = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(path("vigil.toml"))
        .arg("--check-composition")
        .arg(path("bundle.json"))
        .output()
        .unwrap();
    assert!(
        comp_out.status.success(),
        "{}",
        String::from_utf8_lossy(&comp_out.stderr)
    );
    let comp_json: Value = serde_json::from_slice(&comp_out.stdout).unwrap();
    assert_eq!(comp_json["property_proved"], true, "{comp_json}");

    // 4. Reject forward/circular `using` dependencies.
    fs::write(
        path("bad_bundle.json"),
        json!({
            "lemmas_file": "lemmas.sva",
            "lemmas": [
                {"target": "SubReady", "using": ["SubReady"], "reduction": "sub_red.json", "proof": "sub_proof.sva"}
            ]
        })
        .to_string(),
    )
    .unwrap();
    let bad_dep = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(path("vigil.toml"))
        .arg("--check-composition")
        .arg(path("bad_bundle.json"))
        .output()
        .unwrap();
    assert!(!bad_dep.status.success());
    assert!(
        String::from_utf8_lossy(&bad_dep.stderr).contains("earlier proved lemma"),
        "{}",
        String::from_utf8_lossy(&bad_dep.stderr)
    );

    // 5. Reject hardware/variables/assumes inside lemmas_file.
    fs::write(
        path("bad_lemmas.sva"),
        r#"(* vig_scope = "dut" *)
        module BadLemmas;
            bit contraband;
            (* vig_temporal_lemma *)
            property SubReady; @(posedge clk) s_eventually !sub_busy; endproperty
        endmodule"#,
    )
    .unwrap();
    fs::write(
        path("bad_lemmas_bundle.json"),
        json!({
            "lemmas_file": "bad_lemmas.sva",
            "lemmas": [
                {"target": "SubReady", "reduction": "sub_red.json", "proof": "sub_proof.sva"}
            ]
        })
        .to_string(),
    )
    .unwrap();
    let bad_hw = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(path("vigil.toml"))
        .arg("--check-composition")
        .arg(path("bad_lemmas_bundle.json"))
        .output()
        .unwrap();
    assert!(!bad_hw.status.success());

    // 6. Auxiliary lemmas are never selected as configured RTL targets under targets = "all".
    fs::write(
        path("vigil_all.toml"),
        r#"version = 1
[design]
top = "dut"
files = ["dut.sv"]
[verify]
targets = "all"
[[clock]]
signal = "clk"
initial_phase = 0
"#,
    )
    .unwrap();
    let bad_target = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(path("vigil_all.toml"))
        .arg("--lemmas")
        .arg(path("lemmas.sva"))
        .arg("--logic-target")
        .arg("SubReady")
        .arg("--describe-logic")
        .output()
        .unwrap();
    assert!(!bad_target.status.success());
    assert!(
        String::from_utf8_lossy(&bad_target.stderr).contains("auxiliary lemma"),
        "{}",
        String::from_utf8_lossy(&bad_target.stderr)
    );
}

const VIGIL: &str = env!("CARGO_BIN_EXE_vigil");

// Run the actual two-stage CLI and checker mailbox; only the author of the
// candidate files is mocked. The shell can be stopped immediately on acceptance.
fn prove(dir: &Path, script: &str) -> Value {
    let fixture = dir.join("fixture");
    fs::create_dir(&fixture).unwrap();
    two_counters(&fixture);
    let agent = fixture.join("mock-codex");
    fs::write(
        &agent,
        format!(
            r#"#!/bin/sh
set -eu
cat >/dev/null
printf '%s\n' '{{"type":"thread.started","thread_id":"00000000-0000-0000-0000-000000000001"}}'
fixture='{}'
case "$PWD" in */run/proof) cp "$fixture/sub_red.json" candidate.txt; exit;; esac
submit() {{ printf '%s' "$1" > candidate.txt; '{}' --check-candidate .checks candidate.txt || test $? -eq 2; }}
{script}
"#,
            fixture.display(),
            VIGIL
        ),
    )
    .unwrap();
    fs::set_permissions(&agent, fs::Permissions::from_mode(0o700)).unwrap();
    let output = Command::new(VIGIL)
        .arg("--case")
        .arg(dir.join("fixture/vigil.toml"))
        .args(["--prove", "--reduction-checks", "9", "--output-dir"])
        .arg(dir.join("runs"))
        .env("VIGIL_CODEX_BIN", agent)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn prove_caches_temporal_cuts_and_archives_the_replayed_snapshot() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let report = prove(
        dir,
        r#"
cp "$fixture"/*.sva "$fixture"/*_red.json .
leaf='{"target":"SubReady","reduction":"sub_red.json","proof":"sub_proof.sva"}'
prefix="{\"lemmas_file\":\"lemmas.sva\",\"lemmas\":[$leaf]"
bundle="$prefix,"'"goal":{"using":["SubReady"],"reduction":"goal_red.json","proof":"goal_proof.sva"}}'
submit '{"lemmas_file":"lemmas.sva","lemmas":[{"target":"SubReady"}]}'
submit "$prefix,"'"goal":{"using":["SubReady"]}}'
sed -i '/endmodule/i\ (* vig_temporal_lemma *) property Unused; @(posedge clk) s_eventually done; endproperty' lemmas.sva
sed -i '/vig_rank/d' goal_proof.sva
submit "$bundle"
cp "$fixture/goal_proof.sva" .
submit "$bundle"
"#,
    );
    assert_eq!(report["property_proved"], true);
    let archive = Path::new(report["composition_bundle"].as_str().unwrap());
    let root = archive.parent().unwrap().parent().unwrap();
    assert!(!root.join("proof.sva").exists());
    let checks: Vec<Value> = fs::read_to_string(root.join("graph/checks.jsonl"))
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(checks.len(), 4);
    let first = &checks[0]["feedback"];
    assert_eq!(first["describe_only"], true);
    assert_eq!(checks[0]["budget_charged"], false);
    assert!(first["describe"]["context"]["source_conjuncts"]["target"].is_array());
    assert_eq!(
        first["describe"]["bindings"]["atoms"][0]["text"],
        "!sub_busy"
    );
    let second = &checks[1]["feedback"];
    assert_eq!(second["cached_lemmas"][0]["cached"], false);
    assert_ne!(second["describe_only"], true);
    assert_eq!(checks[1]["budget_charged"], true);
    assert_eq!(second["property_proved"], false);
    assert_eq!(
        second["describe"]["bindings"]["atoms"][1]["text"],
        "!sub_busy"
    );
    let third = &checks[2]["feedback"];
    assert_eq!(third["failed_goal"], true);
    assert_eq!(third["cached_lemmas"][0]["cached"], true);
    assert_eq!(third["property_refuted"], false);
    assert!(
        third
            .pointer(third["next_check"]["evidence"].as_str().unwrap())
            .is_some()
    );
    let last = &checks[3]["feedback"];
    assert_eq!(last["cached_lemmas"][0]["cached"], true);
    assert_eq!(last["lemmas"][0]["rtl"]["property_proved"], true);
    assert_eq!(last["goal"]["rtl"]["property_proved"], true);
    fs::remove_dir_all(root.join("graph/proof")).unwrap();
    let output = Command::new(VIGIL)
        .arg("--case")
        .arg(dir.join("fixture/vigil.toml"))
        .arg("--check-composition")
        .arg(archive)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn prove_invalidates_changed_declarations_and_can_finish_by_consequence() {
    let tmp = tempfile::tempdir().unwrap();
    let report = prove(
        tmp.path(),
        r#"
cp "$fixture"/*.sva "$fixture"/*_red.json .
bundle='{"lemmas_file":"lemmas.sva","lemmas":[{"target":"SubReady","reduction":"sub_red.json","proof":"sub_proof.sva"}]}'
submit "$bundle"
inspect="${bundle%\}}"',"goal":{"using":["SubReady"]}}'
submit "$inspect"
printf '\n' >> sub_red.json
submit "$inspect"
printf '\n' >> sub_proof.sva
submit "$inspect"
sed -i "s/!sub_busy/1'b0/" lemmas.sva
submit "$bundle"
cp "$fixture/lemmas.sva" .
# Prove a second cut on RTL using the first, then finish by pure consequence.
sed -i '/endmodule/i\ (* vig_temporal_lemma *) property Finished; @(posedge clk) s_eventually done; endproperty' lemmas.sva
sed -i 's/vig_target = "Goal"/vig_target = "Finished"/' goal_proof.sva
submit '{"lemmas_file":"lemmas.sva","lemmas":[{"target":"SubReady","reduction":"sub_red.json","proof":"sub_proof.sva"},{"target":"Finished","using":["SubReady"],"reduction":"goal_red.json","proof":"goal_proof.sva"}]}'
"#,
    );
    let log = fs::read_to_string(report["graph_run"]["checks_path"].as_str().unwrap()).unwrap();
    let checks: Vec<Value> = log
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(checks[0]["feedback"]["consequence"], "Sat");
    assert!(
        checks[0]["feedback"]["next_check"]
            .as_str()
            .unwrap()
            .contains("cached")
    );
    for (reply, hit) in checks[1..4].iter().zip([true, false, false]) {
        assert_eq!(reply["feedback"]["describe"]["target"], "Goal");
        assert_eq!(reply["feedback"]["cached_lemmas"][0]["cached"], hit);
        assert_eq!(reply["budget_charged"], !hit);
    }
    assert_eq!(checks[4]["feedback"]["failed_leaf"], "SubReady");
    assert_eq!(checks[4]["feedback"]["property_refuted"], false);
    assert_eq!(checks[4]["feedback"]["cached_lemmas"], json!([]));
    assert_eq!(checks[5]["feedback"]["cached_lemmas"][0]["cached"], true);
    assert_eq!(checks[5]["feedback"]["consequence"], "Unsat");
}

#[test]
fn interactive_snapshots_reject_unconfined_paths_even_after_a_describe_entry() {
    use std::os::unix::fs::symlink;
    use vigil::{
        case::Case,
        solver::{Config, Portfolio},
        verification::composition::*,
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    two_counters(dir);
    let workspace = dir.join("proof");
    fs::create_dir(&workspace).unwrap();
    symlink(dir.join("lemmas.sva"), workspace.join("link")).unwrap();
    symlink(dir, workspace.join("parent")).unwrap();
    let case = Case::read(&dir.join("vigil.toml")).unwrap();
    let solver = Portfolio::new(Config::new(VIGIL)).unwrap();
    let ctx = InteractiveContext {
        workspace: &workspace,
        smt_dir: dir,
        clock_observations: &Value::Null,
        cached_solver: &solver,
    };
    let mut cache = CompositionCache::default();
    for (field, path) in [
        ("lemmas_file", "../lemmas.sva"),
        ("lemmas_file", dir.join("lemmas.sva").to_str().unwrap()),
        ("proof", "link"),
        ("reduction", "parent/sub_red.json"),
    ] {
        let mut bundle = json!({"lemmas":[{"target":"SubReady"}],"goal":{}});
        if field == "lemmas_file" {
            bundle[field] = path.into();
        } else {
            fs::copy(dir.join("lemmas.sva"), workspace.join("local.sva")).unwrap();
            bundle["lemmas_file"] = "local.sva".into();
            bundle["goal"][field] = path.into();
        }
        let error = check_interactive(
            &case,
            "Goal",
            &bundle.to_string(),
            &spot(),
            &ctx,
            Some(&mut cache),
        )
        .err()
        .expect("expected path rejection");
        assert!(error.contains(path), "{error}");
    }
}

fn spot() -> vigil::logic::spot::Spot {
    vigil::logic::spot::Spot {
        executable: std::env::var_os("VIGIL_SPOT_BIN").unwrap().into(),
        timeout: std::time::Duration::from_secs(10),
    }
}

#[test]
fn interactive_replay_uses_snapshot_bytes_and_private_smt_answers_but_offline_replay_is_cold() {
    use std::{cell::Cell, sync::Arc};
    use vigil::{
        case::Case,
        logic::{ltl::Ltl, spot::TemporalChecker},
        solver::{Config, Portfolio, SolverCache, Status},
        verification::composition::*,
    };
    struct Edit<'a> {
        workspace: &'a Path,
        edited: Cell<bool>,
    }
    impl TemporalChecker for Edit<'_> {
        fn check_sat(&self, formula: &Ltl) -> Result<Status, String> {
            if !self.edited.replace(true) {
                for name in ["lemmas.sva", "sub_proof.sva", "sub_red.json"] {
                    fs::write(self.workspace.join(name), "changed during check").unwrap();
                }
            }
            spot().check_sat(formula)
        }
    }
    let tmp = tempfile::tempdir().unwrap();
    let workspace = tmp.path();
    let setup = || {
        two_counters(workspace);
        let dut = workspace.join("dut.sv");
        let rtl = fs::read_to_string(&dut)
            .unwrap()
            .replace("s_eventually done", "s_eventually !sub_busy");
        fs::write(dut, rtl).unwrap();
    };
    setup();
    let case = Case::read(&workspace.join("vigil.toml")).unwrap();
    let manifest = json!({"lemmas_file":"lemmas.sva","lemmas":[{"target":"SubReady","reduction":"sub_red.json","proof":"sub_proof.sva"}]}).to_string();
    let smt = Arc::new(SolverCache::new());
    let solver = Portfolio::new(Config::new(VIGIL))
        .unwrap()
        .with_cache(smt.clone());
    let mut ctx = InteractiveContext {
        workspace,
        smt_dir: workspace,
        clock_observations: &Value::Null,
        cached_solver: &solver,
    };
    let mut leaves = CompositionCache::default();
    let original = fs::read_to_string(workspace.join("sub_proof.sva")).unwrap();
    let edit = Edit {
        workspace,
        edited: Cell::new(false),
    };
    let (feedback, snapshot) =
        check_interactive(&case, "Goal", &manifest, &edit, &ctx, Some(&mut leaves)).unwrap();
    assert!(edit.edited.get());
    assert_eq!(feedback["accepted"], true, "{feedback}");
    let snapshot = snapshot.unwrap();
    assert_eq!(snapshot.lemmas[0].proof, original);
    assert_ne!(
        fs::read_to_string(workspace.join("sub_proof.sva")).unwrap(),
        original
    );
    setup();
    let broken = Portfolio::new(Config::new("/bin/false"))
        .unwrap()
        .with_cache(smt.clone());
    ctx.cached_solver = &broken;
    let before = smt.stats();
    let (warm, accepted) =
        check_interactive(&case, "Goal", &manifest, &spot(), &ctx, Some(&mut leaves)).unwrap();
    assert!(accepted.is_some() && warm["accepted"] == true, "{warm}");
    assert_eq!(warm["cached_lemmas"][0]["cached"], true);
    assert!(smt.stats().hits > before.hits); // The leaf was actually replayed.
    assert_eq!(smt.stats().misses, before.misses);

    // A partial final submission must freshly check the completed prefix (no
    // leaf-cache reads or writes), but the same private SMT answers suffice.
    let mut partial: Value = serde_json::from_str(&manifest).unwrap();
    partial["goal"] = json!({"using":["SubReady"]});
    let before = smt.stats();
    let (hole, accepted) =
        check_interactive(&case, "Goal", &partial.to_string(), &spot(), &ctx, None).unwrap();
    assert!(accepted.is_none());
    assert_eq!(hole["describe"]["target"], "Goal", "{hole}");
    assert_eq!(hole["cached_lemmas"][0]["cached"], false);
    assert!(smt.stats().hits > before.hits);
    assert_eq!(smt.stats().misses, before.misses);

    let before = smt.stats();
    let path = workspace.join("composition.json");
    fs::write(&path, &manifest).unwrap();
    for offline in [
        replay_snapshot(&case, "Goal", &snapshot, &spot(), &broken),
        replay(&case, "Goal", &path, &spot(), &broken),
    ] {
        let report = offline.unwrap();
        assert_eq!(report["property_proved"], false, "{report}");
    }
    assert_eq!(smt.stats(), before);

    // The certificate and AP bindings are unchanged, but the counter stops
    // making progress. A cached leaf verdict cannot cross acceptance replay.
    let dut = workspace.join("dut.sv");
    let rtl = fs::read_to_string(&dut)
        .unwrap()
        .replace("sub_cnt - 2'd1", "sub_cnt - 2'd0");
    fs::write(dut, rtl).unwrap();
    ctx.cached_solver = &solver;
    let (failed, snapshot) =
        check_interactive(&case, "Goal", &manifest, &spot(), &ctx, Some(&mut leaves)).unwrap();
    assert!(snapshot.is_none());
    assert_eq!(failed["accepted"], false);
    assert_eq!(failed["cached_lemmas"][0]["cached"], true);
    assert_eq!(failed["failed_leaf"], "SubReady");
    assert!(smt.stats().misses > before.misses);
}
