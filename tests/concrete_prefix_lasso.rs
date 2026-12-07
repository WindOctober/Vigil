use serde_json::Value;
use std::{fs, process::Command};
const CLOCK: &str = "clock = [{ signal = 'clk', initial_phase = 0 }]";
const SIMPLE: &str = "module dut(input bit clk, d); Goal: assert property (@(posedge clk) s_eventually d); endmodule";
const GRAPH: &str = "(* vig_initial,vig_node *) property Trap; !d; endproperty\n(* vig_edge,vig_from=\"Trap\",vig_to=\"Trap\" *) property E; 1'b1; endproperty";
fn output(rtl: &str, config: &str, attrs: &str, body: &str, assume: &str) -> std::process::Output {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    fs::write(path.join("dut.sv"), rtl).unwrap();
    fs::write(path.join("vigil.toml"),format!("version = 1\ndesign = {{top='dut', files=['dut.sv']}}\nverify={{targets=['Goal']}}\n{config}\n")).unwrap();
    fs::write(
        path.join("candidate.txt"),
        format!(
            "(* vig_target=\"Goal\",vig_clause=\"clause-001\",{attrs} *) module P; {body} endmodule"
        ),
    )
    .unwrap();
    fs::write(
        path.join("reduction.json"),
        format!(r#"{{"target":"G F ap0","assumptions":"{assume}"}}"#),
    )
    .unwrap();
    Command::new(env!("CARGO_BIN_EXE_vigil"))
        .current_dir(path)
        .args([
            "--case",
            "vigil.toml",
            "--check-reduction",
            "reduction.json",
            "--check-proof",
            "candidate.txt",
        ])
        .output()
        .unwrap()
}
fn run(rtl: &str, config: &str, attrs: &str, body: &str, assume: &str) -> Value {
    let output = output(rtl, config, attrs, body, assume);
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&output.stderr)))
}
fn check(report: Value, kind: &str, yes: bool) -> Value {
    assert_eq!(report["property_refuted"], yes, "{report}");
    let o = &report["rtl"]["obligations"][0];
    assert_eq!(o["kind"], kind, "{report}");
    o.clone()
}
#[test]
fn long_prefix_pins_symbolic_round() {
    let rtl = "module dut(input bit clk); bit [5:0] count=0; always_ff @(posedge clk) if(count<50) count<=count+1'b1; Goal: assert property (@(posedge clk) s_eventually (count!=50)); endmodule";
    let g = GRAPH.replace("!d", "count==50");
    let a = r#"vig_prefix_trace="200*",vig_cycle="E,E,E,E""#;
    let o = check(
        run(rtl, CLOCK, a, &g, "True"),
        "concrete_prefix_lasso",
        true,
    );
    assert_eq!(o["prefix_steps"], 200);
    check(
        run(rtl, CLOCK, &a.replace("200*", "4*"), &g, "True"),
        "concrete_prefix_head_mismatch",
        false,
    );
    let g = GRAPH.replace("!d", "1'b1");
    let o = check(
        run(rtl, CLOCK, &a.replace("200*", "4*"), &g, "True"),
        "concrete_prefix_lasso",
        false,
    );
    assert_eq!(o["status"], "Unsat");
}
#[test]
fn full_concrete_checks_entire_boundary() {
    let a = r#"vig_prefix_trace="init: d=0; 8*",vig_cycle_trace="4*""#;
    let o = check(
        run(SIMPLE, CLOCK, a, "", "True"),
        "concrete_trace_lasso",
        true,
    );
    assert_eq!(o["init_check"], "ground");
    let o = check(
        run(SIMPLE, CLOCK, &a.replace("4*", "3*"), "", "True"),
        "concrete_cycle_not_closed",
        false,
    );
    assert!(o["mismatches"].to_string().contains("@dut.clk"));
}
#[test]
fn recurrent_entry_then_extension() {
    let rtl = "module dut(input bit clk); bit q=0;bit [31:0] counter=0;always_ff @(posedge clk) begin q<=q; counter<=counter+1'b1;end Goal:assert property (@(posedge clk) s_eventually q);endmodule";
    let o = check(
        run(
            rtl,
            CLOCK,
            r#"vig_prefix_trace="200*",vig_cycle="E,E,E,E",vig_recurrent="Trap""#,
            &GRAPH.replace("!d", "!q"),
            "True",
        ),
        "recurrent_region",
        true,
    );
    assert_eq!(o["checks"][0]["status"], "Sat");
    assert_eq!(o["checks"][1]["status"], "Unsat");
}
#[test]
fn multiclock_checks_rate_constraints() {
    let conf = "clock = [{ signal='clk', initial_phase=0, rate_inputs=['d'] },{ signal='slow',initial_phase=0 }]";
    let rtl = SIMPLE.replace("clk, d", "clk, slow, d");
    let a = r#"vig_prefix_trace="init:d=0; @slow; 3*@slow",vig_cycle_trace="4*@clk,slow""#;
    check(run(&rtl, conf, a, "", "True"), "concrete_trace_lasso", true);
    check(
        run(&rtl, conf, &a.replace("@slow;", "@slow d=1;"), "", "True"),
        "concrete_prefix_step_failed",
        false,
    );
}
#[test]
fn existential_startup_with_sram() {
    let conf = format!(
        "{CLOCK}\n[initialization]\nkind='sequence'\nuninitialized='language_default'\nsteps=[{{assume='!clk && !d'}}, {{assume='clk && !d'}}, {{assume='!clk && !d'}}]"
    );
    let rtl = "module dut(input bit clk,d); logic [7:0] mem[0:3]; bit q; always_ff @(posedge clk) begin q<=d; if(d) mem[0]<=8'hff;end Goal: assert property (@(posedge clk) s_eventually (q || mem[0] === 8'hff));endmodule";
    let attr = r#"vig_cycle_trace="init:@clk=0,d=0;4*""#;
    let o = check(
        run(rtl, &conf, attr, "", "True"),
        "concrete_trace_lasso",
        true,
    );
    assert_eq!(o["init_check"], "smt");
    // The projected scalars and pinned array must satisfy the *same* startup.
    for overrides in ["mem[0]=0", "q=1"] {
        check(
            run(
                rtl,
                &conf,
                &attr.replace("d=0;", &format!("d=0,{overrides};")),
                "",
                "True",
            ),
            "concrete_prefix_init_failed",
            false,
        );
    }
}
#[test]
fn rejects_inconsistent_init_and_unfair_rounds() {
    let rtl = SIMPLE
        .replace(
            "endmodule",
            "Env: assume property (@(posedge clk) s_eventually en); endmodule",
        )
        .replace("clk, d", "clk,d,en");
    let a = r#"vig_cycle_trace="init: d=0,en=0;4*""#;
    check(
        run(&rtl, CLOCK, a, "", "G F ap1"),
        "concrete_cycle_acceptance_failed",
        false,
    );
    check(
        run(
            SIMPLE,
            CLOCK,
            r#"vig_cycle_trace="init: @clk=2;4*""#,
            "",
            "True",
        ),
        "concrete_prefix_init_failed",
        false,
    );
    let rtl = rtl.replace(
        "Env: assume property (@(posedge clk) s_eventually en);",
        "always_comb assume (en);",
    );
    check(
        run(
            &rtl,
            CLOCK,
            r#"vig_prefix_trace="init:en=1,d=0;4*; en=0;4*",vig_cycle_trace="4*""#,
            "",
            "True",
        ),
        "concrete_prefix_step_failed",
        false,
    );
    let rtl=SIMPLE.replace("clk, d","clk,d,x,y").replace("endmodule","Env: assume property (@(posedge clk) (s_eventually always x) or (always s_eventually y));endmodule");
    check(
        run(
            &rtl,
            CLOCK,
            r#"vig_cycle_trace="init:d=0,x=1,y=0;4*;x=0;3*;x=1;3*""#,
            "",
            "F G ap1 | G F ap2",
        ),
        "concrete_cycle_acceptance_failed",
        false,
    );
}
#[test]
fn trace_validation_and_limits() {
    for (attrs, message) in [
        (r#"vig_prefix_trace="1*""#, "require vig_cycle"),
        (r#"vig_cycle="E",vig_cycle_trace="4*""#, "excludes"),
        (
            r#"vig_prefix="",vig_prefix_trace="",vig_cycle="E""#,
            "excludes",
        ),
        (r#"vig_recurrent="Trap",vig_cycle_trace="4*""#, "excludes"),
        (
            r#"vig_using="",vig_cycle_trace="4*""#,
            "not witness constraints",
        ),
        (r#"vig_prefix_trace="8192*",vig_cycle="E""#, "8192"),
        (
            r#"vig_prefix_trace="1*",vig_cycle_trace="init:d=0;4*""#,
            "empty prefix",
        ),
        (r#"vig_cycle_trace="init:d=0""#, "at least one step"),
    ] {
        let out = output(SIMPLE, CLOCK, attrs, GRAPH, "True");
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(message),
            "{attrs}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let o = check(
        run(
            SIMPLE,
            CLOCK,
            r#"vig_prefix_trace="4*;clk=0",vig_cycle_trace="4*""#,
            "",
            "True",
        ),
        "concrete_prefix_step_failed",
        false,
    );
    assert_eq!(o["step"], 4);
    assert!(o["reason"].as_str().unwrap().contains("@clk"));
    check(
        run(
            SIMPLE,
            CLOCK,
            r#"vig_prefix_trace="8188*",vig_cycle_trace="4*""#,
            "",
            "True",
        ),
        "concrete_trace_lasso",
        true,
    );
}
#[test]
fn array_deltas_resolve_sv_indices_and_clock_aliases_bind_at_the_head() {
    let rtl = "module dut(input bit clk,input bit [7:0] data[2:1]); Goal:assert property (@(posedge clk) s_eventually (data[1]!=8'h42));endmodule";
    let prefix = r#"vig_prefix_trace="init:data=0, dut.data[1]=8'h42;4* data[2]=8'h55""#;
    check(
        run(
            rtl,
            CLOCK,
            &format!(r#"{prefix},vig_cycle_trace="4*""#),
            "",
            "True",
        ),
        "concrete_trace_lasso",
        true,
    );
    let g = format!(
        r#"(* vig_observe="clock_phase",vig_of="clk" *) bit [1:0] phase; {}"#,
        GRAPH.replace("!d", "phase[1]==clk")
    );
    check(
        run(
            rtl,
            CLOCK,
            &format!(r#"{prefix},vig_cycle="E,E,E,E""#),
            &g,
            "True",
        ),
        "concrete_prefix_lasso",
        true,
    );
}
