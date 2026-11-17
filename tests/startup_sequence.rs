use serde_json::json;
use vigil::ffi::CompileRequest;
use vigil::frontend::lower_with_startup;
use vigil::initialization::Sequence;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};

fn request(top: &str) -> CompileRequest {
    CompileRequest {
        source_files: vec![
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/fixtures/startup_sequence.sv"
            )
            .into(),
        ],
        top_modules: vec![top.into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        allow_hierarchical_const: false,
    }
}

fn sequence() -> Sequence {
    serde_json::from_value(json!({
        "uninitialized":"symbolic_bits",
        "steps":[
            {"assume":"clk == 0 && rst_n == 1 && seed <= 4'd10"},
            {"assume":"clk == 0 && rst_n == 0", "hold":["seed"]},
            {"assume":"clk == 1 && rst_n == 0", "hold":["seed"]},
            {"assume":"clk == 0 && rst_n == 0", "hold":["seed"]},
            {"assume":"clk == 0 && rst_n == 1", "hold":["seed"]},
            {"assume":"clk == 0 && rst_n == 1"}
        ]
    }))
    .unwrap()
}

fn statuses(sequence: &Sequence, expected: &str) -> Result<(Status, Status), String> {
    statuses_for(&request("startup_sequence"), sequence, expected)
}

fn statuses_for(
    request: &CompileRequest,
    sequence: &Sequence,
    expected: &str,
) -> Result<(Status, Status), String> {
    let model = format!(
        "module M; (* vig_node, vig_initial *) property Expected; {expected}; endproperty endmodule"
    );
    let (loaded, initial) =
        lower_with_startup(request, &model, "check.sva", sequence).map_err(|e| e.to_string())?;
    let resolved = initial;
    let mut expressions = resolved.predicates.clone();
    expressions.push(loaded.graph.nodes()[0].predicate);
    let mut system = TransitionSystem::with_expressions(&loaded.design.design, &expressions)
        .map_err(|e| e.to_string())?;
    let initial = system
        .initial_state(
            &loaded.design.design,
            &InitialOptions {
                uninitialized: resolved.uninitialized,
                sequence: resolved.predicates.clone(),
                sequence_holds: resolved.holds.clone(),
                stable_event_inputs: true,
                ..Default::default()
            },
        )
        .map_err(|e| e.to_string())?;
    let expected = system
        .formula
        .is_true(system.pre_expressions[&loaded.graph.nodes()[0].predicate].clone());
    let wrong = system.formula.not(expected);
    let mut result = None;
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        let nonempty = solver
            .check(&Query::new(std::slice::from_ref(&initial.predicate), &[]).unwrap())
            .unwrap()
            .status;
        let escapes = solver
            .check(&Query::new(&[initial.predicate.clone(), wrong.clone()], &[]).unwrap())
            .unwrap()
            .status;
        if let Some(previous) = result {
            assert_eq!((nonempty, escapes), previous, "{backend:?}");
        }
        result = Some((nonempty, escapes));
    }
    Ok(result.unwrap())
}

#[test]
fn startup_preserves_symbolic_relations_without_leaking_input_constraints() {
    let mut sequence = sequence();
    assert_eq!(
        statuses(
            &sequence,
            "q <= 10 && q === a && declared === 7 && !$isunknown(untouched)"
        )
        .unwrap(),
        (Status::Sat, Status::Unsat)
    );
    for not_implied in [
        "q === 0",
        "q === 10",
        "untouched === 0",
        "seed <= 10",
        "q === seed",
    ] {
        assert_eq!(
            statuses(&sequence, not_implied).unwrap(),
            (Status::Sat, Status::Sat),
            "{not_implied}"
        );
    }
    // This boundary has no event: only the explicit hold can preserve the seed.
    sequence.steps.last_mut().unwrap().hold = vec!["seed".into()];
    assert_eq!(
        statuses(&sequence, "q === seed && seed <= 10").unwrap(),
        (Status::Sat, Status::Unsat)
    );
}

#[test]
fn only_the_rtl_event_updates_synchronous_storage() {
    let mut sequence = sequence();
    sequence.steps.truncate(2);
    assert_eq!(
        statuses(&sequence, "a === seed && a <= 10").unwrap(),
        (Status::Sat, Status::Unsat)
    );
    assert_eq!(
        statuses(&sequence, "q === seed").unwrap(),
        (Status::Sat, Status::Sat)
    );
    sequence.steps[0].assume = "clk == 0 && rst_n == 1 && seed == 3".into();
    sequence.steps[1].assume = "clk == 0 && rst_n == 0 && seed == 4".into();
    assert_eq!(statuses(&sequence, "1'b1").unwrap().0, Status::Unsat);
}

#[test]
fn startup_rejects_storage_constraints_bad_names_and_temporal_expressions() {
    for bad in [
        "q == 0",
        "missing == 0",
        "s_eventually (seed == 0)",
        "$past(seed) == 0",
        "seed == 0; endproperty",
    ] {
        let mut sequence = sequence();
        sequence.steps[0].assume = bad.into();
        assert!(statuses(&sequence, "1'b1").is_err(), "{bad}");
    }
    let mut sequence = sequence();
    sequence.steps[1].hold = vec!["q".into()];
    assert!(statuses(&sequence, "1'b1").is_err());
}
