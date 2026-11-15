use std::process::Command;

use serde_json::json;
use vigil::case::Case;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{InitialOptions, InputDomain, TransitionSystem};

#[test]
fn input_domain_controls_startup_and_steps_without_changing_internal_four_state_values() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("design.sv"),
        r#"
        module dut(input logic clk, d, input bit binary, output logic q);
            always @(posedge clk) q <= d;
            Progress: assume property (@(posedge clk) s_nexttime 1'b1);
            Goal: assert property (@(posedge clk) s_eventually !$isunknown(d));
        endmodule
    "#,
    )
    .unwrap();
    let proof = r#"(* vig_target="Goal" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
    endmodule"#;
    std::fs::write(dir.path().join("proof.sva"), proof).unwrap();
    for (domain, expected) in [(None, Status::Unsat), (Some("four_state"), Status::Sat)] {
        let mut config =
            json!({"top":"dut", "files":["design.sv"], "targets":["Goal"], "clocks":["clk"]});
        if let Some(domain) = domain {
            config["input_domain"] = json!(domain);
        }
        let path = dir.path().join("case.json");
        std::fs::write(&path, config.to_string()).unwrap();
        let case = Case::read(&path).unwrap();
        let loaded = vigil::frontend::lower_with_model(&case.request, proof, "proof.sva").unwrap();
        let d = &loaded.design.design;
        let mut s = TransitionSystem::with_options(d, &[], case.transition_options()).unwrap();
        s.schedule_clocks(d, &case.clocks).unwrap();
        let initial = s
            .initial_state(d, &InitialOptions::default())
            .unwrap()
            .predicate;
        let input = s
            .inputs
            .iter()
            .find(|i| d.signal(i.signal).name == "d")
            .unwrap()
            .clone();
        let binary = s
            .inputs
            .iter()
            .find(|i| d.signal(i.signal).name == "binary")
            .unwrap()
            .clone();
        let q = s
            .updates
            .iter()
            .find(|u| d.signal(u.signal).name == "q")
            .unwrap()
            .clone();
        let x = s.formula.logic_x(1, false);
        let z = s.formula.logic_z(1, false);
        let before_x = s.formula.same_value(input.before, x.clone());
        let after_z = s.formula.same_value(input.sampled, z);
        let binary_x = s.formula.same_value(binary.sampled, x.clone());
        let initial_q_x = s.formula.same_value(q.before, x);
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let solver = Portfolio::new(config).unwrap();
            for (query, expected) in [
                (vec![initial.clone(), before_x.clone()], expected),
                (vec![s.relation.clone(), after_z.clone()], expected),
                (vec![binary_x.clone()], Status::Unsat),
                (vec![initial.clone(), initial_q_x.clone()], Status::Sat),
            ] {
                assert_eq!(
                    solver
                        .check(&Query::new(&query, &[]).unwrap())
                        .unwrap()
                        .status,
                    expected
                );
            }
        }
        // Exercise case -> certificate -> sampled reconstruction -> report.
        let output = Command::new(env!("CARGO_BIN_EXE_vigil"))
            .args([
                "--case",
                path.to_str().unwrap(),
                "--certificate",
                dir.path().join("proof.sva").to_str().unwrap(),
            ])
            .output()
            .unwrap();
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(
            report["conditional_on"]["input_domain"],
            domain.unwrap_or("two_state"),
            "{report}; stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            report["verdict"] == "Proven",
            case.input_domain == InputDomain::TwoState,
            "{report}"
        );
    }
}
