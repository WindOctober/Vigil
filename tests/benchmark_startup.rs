//! An imported reset protocol followed by a checked reachable stalled lasso.
use vigil::case::Case;
use vigil::initialization::Initialization;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};

fn case(number: u32) -> Case {
    Case::read(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "benchmark/Liveness/cases/LIV-{number:06}/case.json"
        )),
    )
    .unwrap()
}

#[test]
fn upstream_fifo_environment_fairness_has_a_reachable_stalled_lasso() {
    let case = case(350);
    // This target lives inside an elaborated generate branch. It is an
    // assertion about downstream behavior, not a downstream assumption.
    // Use the raw transition component for this response target.
    let Initialization::Sequence(sequence) = &case.initialization else {
        panic!("clocked startup required")
    };
    let (loaded, initial) = vigil::frontend::lower_with_startup(
        &case.request,
        r#"
        (* vig_scope="fifo.u_vigil_fifo_sva", vig_target="as__fifo_fairness" *) module Trace;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_node *) property Waiting; rst_n && out_val && !out_rdy; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
        endmodule"#,
        "fifo-stalled.sva",
        sequence,
    )
    .unwrap();
    assert!(loaded.graph.contract().temporal.is_empty());
    let resolved = initial;
    let d = &loaded.design.design;
    let bad = loaded.graph.nodes()[1].predicate;
    let mut expressions = loaded.graph.state_expressions();
    expressions.extend_from_slice(&resolved.predicates);
    for release_ready in [false, true] {
        let mut f = Formula::default();
        let mut frames: Vec<TransitionSystem> = Vec::new();
        let mut constraints = Vec::new();
        for index in 0..10 {
            let mut s =
                TransitionSystem::with_options(d, &expressions, case.transition_options()).unwrap();
            s.schedule_clocks(d, &case.clocks).unwrap();
            constraints.push(s.relation.clone());
            for premise in &loaded.graph.contract().assumptions {
                constraints.push(f.is_true(s.pre_expressions[&premise.expression].clone()));
                constraints.push(f.is_true(s.post_expressions[&premise.expression].clone()));
            }
            constraints.push(
                vigil::environment::step_constraints(d, loaded.graph.contract(), &mut s).unwrap(),
            );
            if index == 0 {
                constraints.push(
                    s.initial_state(
                        d,
                        &InitialOptions {
                            uninitialized: resolved.uninitialized,
                            sequence: resolved.predicates.clone(),
                            sequence_holds: resolved.holds.clone(),
                            stable_event_inputs: true,
                            ..Default::default()
                        },
                    )
                    .unwrap()
                    .predicate,
                );
            }
            for (after, boundary) in [(false, index), (true, index + 1)] {
                for input in &s.inputs {
                    let value = if after {
                        input.sampled.clone()
                    } else {
                        input.before.clone()
                    };
                    let bits = match d.signal(input.signal).name.as_str() {
                        "clk" => (boundary / 2) % 2,
                        "rst_n" => 1,
                        "in_val" => usize::from((1..=2).contains(&boundary)),
                        "out_rdy" => usize::from(release_ready && boundary >= 7),
                        "in_data" | "symb_in_transid" => 0,
                        name => panic!("unexpected input {name}"),
                    };
                    let expected = f.logic_known(value.width(), bits as u64, value.signed());
                    constraints.push(f.same_value(value, expected));
                }
            }
            if let Some(previous) = frames.last() {
                for (a, b) in previous.updates.iter().zip(&s.updates) {
                    constraints.push(f.same_value(a.after.clone(), b.before.clone()));
                }
                for (a, b) in previous.inputs.iter().zip(&s.inputs) {
                    constraints.push(f.same_value(a.sampled.clone(), b.before.clone()));
                }
                for (a, b) in previous.histories.iter().zip(&s.histories) {
                    constraints.push(f.same_value(a.after.clone(), b.before.clone()));
                }
                constraints.push(
                    f.eq(
                        previous.clock_model.as_ref().unwrap().clocks[0]
                            .next
                            .clone(),
                        s.clock_model.as_ref().unwrap().clocks[0].current.clone(),
                    ),
                );
            }
            frames.push(s);
        }
        // Boundaries 5 and 9 precede consecutive rising edges. The complete
        // state, including input history and scheduler phase, repeats.
        let (start, end) = (&frames[5], &frames[9]);
        for s in &frames[5..=9] {
            constraints.push(f.is_true(s.pre_expressions[&bad].clone()));
        }
        for (a, b) in start.updates.iter().zip(&end.updates) {
            constraints.push(f.same_value(a.before.clone(), b.before.clone()));
        }
        for (a, b) in start.inputs.iter().zip(&end.inputs) {
            constraints.push(f.same_value(a.before.clone(), b.before.clone()));
        }
        for (a, b) in start.histories.iter().zip(&end.histories) {
            constraints.push(f.same_value(a.before.clone(), b.before.clone()));
        }
        constraints.push(
            f.eq(
                start.clock_model.as_ref().unwrap().clocks[0]
                    .current
                    .clone(),
                end.clock_model.as_ref().unwrap().clocks[0].current.clone(),
            ),
        );
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let result = Portfolio::new(config)
                .unwrap()
                .check(&Query::new(&constraints, &[]).unwrap())
                .unwrap();
            assert_eq!(
                result.status,
                if release_ready {
                    Status::Unsat
                } else {
                    Status::Sat
                },
                "{backend:?}"
            );
        }
    }
}
