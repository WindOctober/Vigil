use vigil::ffi::CompileRequest;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::transition::{InitialOptions, TransitionSystem, UndrivenNets};
use vigil::vir::*;

fn request(path: &std::path::Path) -> CompileRequest {
    CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["dut".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        allow_hierarchical_const: false,
    }
}

fn check(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let answer = Portfolio::new(config)
            .unwrap()
            .check(&Query::new(assertions, &[]).unwrap())
            .unwrap();
        assert_eq!(answer.status, expected, "{backend:?}");
    }
}

#[test]
fn undriven_inputs_change_per_step_without_overriding_connections_or_startup_domains() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(
        &path,
        r#"
        module leaf(output wire [1:0] floating); endmodule
        module dut(input logic clk, rst_n, external_data);
            wire [1:0] choice;
            wire [1:0] connected;
            leaf child(connected);
            wire [1:0] driven = ~choice;
            logic [1:0] q;
            initial q = choice;
            always @(posedge clk or negedge rst_n)
                if (!rst_n) q <= choice; else q <= driven;
        endmodule
    "#,
    )
    .unwrap();
    let mut d = vigil::frontend::lower(&request(&path)).unwrap().design;
    let mut requested = Vec::new();
    for name in ["choice", "connected", "driven"] {
        let signal = d.signals().iter().find(|s| s.name == name).unwrap().clone();
        requested.push(d.add_expr(Expr {
            kind: ExprKind::Signal(signal.id),
            ty: signal.ty,
            source: None,
        }));
    }
    for mode in [UndrivenNets::Ieee, UndrivenNets::Symbolic] {
        let mut s = TransitionSystem::with_options(
            &d,
            &requested,
            vigil::symbolic::transition::TransitionOptions {
                input_domain: vigil::symbolic::transition::InputDomain::FourState,
                undriven_nets: mode,
                ..Default::default()
            },
        )
        .unwrap();
        let choice = s.pre_expressions[&requested[0]].clone();
        let next_choice = s.post_expressions[&requested[0]].clone();
        let other = s.pre_expressions[&requested[1]].clone();
        let driven = s.pre_expressions[&requested[2]].clone();
        let q = s
            .updates
            .iter()
            .find(|u| d.signal(u.signal).name == "q")
            .unwrap()
            .before
            .clone();
        let initial = s
            .initial_state(&d, &InitialOptions::default())
            .unwrap()
            .predicate;
        let equal = s.formula.same_value(q.clone(), choice.clone());
        let wrong = s.formula.not(equal);
        check(std::slice::from_ref(&initial), Status::Sat);
        check(&[initial, wrong], Status::Unsat);

        let reset = d.signals().iter().find(|s| s.name == "rst_n").unwrap().id;
        let startup = s
            .initial_state(
                &d,
                &InitialOptions {
                    after_reset: Some(reset),
                    reset_active_level: Some(false),
                    ..Default::default()
                },
            )
            .unwrap()
            .predicate;
        let equal = s.formula.same_value(q, choice.clone());
        let wrong = s.formula.not(equal);
        check(std::slice::from_ref(&startup), Status::Sat);
        check(&[startup, wrong], Status::Unsat);

        if mode == UndrivenNets::Ieee {
            let z = s.formula.logic_z(2, false);
            for value in [choice, next_choice, other] {
                let same = s.formula.same_value(value, z.clone());
                let wrong = s.formula.not(same);
                check(&[wrong], Status::Unsat);
            }
            let x = s.formula.logic_x(2, false);
            let same = s.formula.same_value(driven, x);
            let wrong = s.formula.not(same);
            check(&[wrong], Status::Unsat);
        } else {
            let zero = s.formula.logic_known(2, 0, false);
            let one = s.formula.logic_known(2, 1, false);
            // Distinct nets and consecutive frames are independently selectable.
            let old_zero = s.formula.same_value(choice.clone(), zero);
            let new_one = s.formula.same_value(next_choice, one.clone());
            let other_one = s.formula.same_value(other, one);
            check(
                &[s.relation.clone(), old_zero.clone(), new_one, other_one],
                Status::Sat,
            );
            let all_ones = s.formula.logic_known(2, 3, false);
            let inverted = s.formula.same_value(driven, all_ones);
            let wrong = s.formula.not(inverted);
            check(&[old_zero, wrong], Status::Unsat);
            let zero = s.formula.bits(2, 0);
            let known = s.formula.eq(choice.special(), zero);
            let unknown = s.formula.not(known);
            check(&[unknown], Status::Unsat);
            assert_eq!(
                s.net_semantics.symbolic_signals,
                ["dut.choice", "dut.child.floating"]
            );
        }
        // The mode does not narrow existing four-state top-level inputs.
        let external = s
            .inputs
            .iter()
            .find(|i| d.signal(i.signal).name == "external_data")
            .unwrap()
            .before
            .clone();
        let x = s.formula.logic_x(1, false);
        let is_x = s.formula.same_value(external, x);
        check(&[is_x], Status::Sat);
    }
}

#[test]
fn configured_net_semantics_reach_cli_coverage_and_are_reported() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("design.sv"),
        r#"
        module dut(input bit clk);
            wire [1:0] choice;
            Goal: assert property (@(posedge clk) s_eventually (choice === 2'bzz));
        endmodule
    "#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("proof.sva"),
        r#"
        (* vig_target="Goal" *) module Proof;
            (* vig_node, vig_initial *) property Any; choice === 2'bzz; endproperty
            (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        endmodule
    "#,
    )
    .unwrap();
    for (mode, proven) in [("ieee", true), ("symbolic", false)] {
        let config = serde_json::json!({"version":1,"design":{"top":"dut","files":["design.sv"],"undriven_nets":mode},"verify":{"targets":["Goal"]},"clock":[{"signal":"clk"}]});
        std::fs::write(
            dir.path().join("vigil.toml"),
            toml::to_string(&config).unwrap(),
        )
        .unwrap();
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_vigil"))
            .arg("--case")
            .arg(dir.path().join("vigil.toml"))
            .arg("--verify-abstraction")
            .arg("--certificate")
            .arg(dir.path().join("proof.sva"))
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            proven,
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["verdict"] == "Proven", proven, "{report}");
        assert_eq!(report["conditional_on"]["net_semantics"]["mode"], mode);
        if !proven {
            assert_eq!(
                report["conditional_on"]["net_semantics"]["symbolic_signals"],
                serde_json::json!(["dut.choice"])
            );
        }
    }
}

#[test]
fn symbolic_mode_does_not_hide_pull_nets_partial_drivers_or_combinational_cycles() {
    for (body, ieee_supported) in [
        ("tri0 w;", false),
        ("wire [3:0] w; assign w[1:0] = 0;", true),
        ("wire w; assign w = ~w;", false),
        ("wire [3:0] w; assign w[2:0] = 0; assign w[3:2] = 3;", false),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("design.sv");
        std::fs::write(&path, format!("module dut; {body} endmodule")).unwrap();
        let d = vigil::frontend::lower(&request(&path)).unwrap().design;
        for mode in [UndrivenNets::Ieee, UndrivenNets::Symbolic] {
            assert_eq!(
                TransitionSystem::with_net_mode(&d, &[], mode).is_ok(),
                mode == UndrivenNets::Ieee && ieee_supported,
                "{mode:?}: {body}"
            );
        }
    }
}

#[test]
fn original_fifo_reaches_sampled_history_without_dropping_its_stability_assumption() {
    let case = vigil::case::Case::read(std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/cases/LIV-000351/vigil.toml"
    )))
    .unwrap();
    let proof = r#"(* vig_scope="fifo.u_vigil_fifo_sva", vig_target="as__fifo_transid_eventual_response" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        endmodule"#;
    let loaded = vigil::frontend::lower_with_model(&case.request, proof, "proof.sva").unwrap();
    // The original RTL and its source stability premise both remain intact.
    let s =
        TransitionSystem::with_net_mode(&loaded.design.design, &[], case.undriven_nets).unwrap();
    assert_eq!(
        s.net_semantics.symbolic_signals,
        ["fifo.u_vigil_fifo_sva.symb_in_transid"]
    );
    let mut s = TransitionSystem::with_options(
        &loaded.design.design,
        &loaded.graph.state_expressions(),
        case.transition_options(),
    )
    .unwrap();
    s.schedule_clocks(&loaded.design.design, &case.clocks)
        .unwrap();
    let h = s.histories[0].clone();
    let environment = vigil::environment::step_constraints(
        &loaded.design.design,
        loaded.graph.contract(),
        &mut s,
    )
    .unwrap();
    let clock = s
        .inputs
        .iter()
        .find(|i| i.signal == h.clock)
        .unwrap()
        .clone();
    let rise = vigil::symbolic::transition::event_condition(
        &mut s.formula,
        &clock.before,
        &clock.sampled,
        EdgeKind::PosEdge,
    )
    .unwrap();
    let same = s.formula.same_value(h.before, h.sampled);
    let changed = s.formula.not(same);
    let reset = s
        .inputs
        .iter()
        .find(|i| loaded.design.design.signal(i.signal).name == "rst_n")
        .unwrap()
        .sampled
        .clone();
    let released = s.formula.is_true(reset);
    check(
        &[environment.clone(), rise.clone(), released.clone()],
        Status::Sat,
    );
    check(&[environment, rise, changed, released], Status::Unsat);
}
