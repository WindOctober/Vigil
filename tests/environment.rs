use vigil::environment::step_constraints;
use vigil::ffi::CompileRequest;
use vigil::frontend::{FrontendError, LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::TransitionSystem;

fn load(top: &str, attributes: &str, members: &str) -> Result<LoweredModel, FrontendError> {
    lower_with_model(
        &CompileRequest {
            source_files: vec![format!(
                "{}/tests/fixtures/source_environment.sv",
                env!("CARGO_MANIFEST_DIR")
            )],
            include_dirs: vec![],
            defines: vec![],
            top_modules: vec![top.into()],
            parameters: vec![],
        },
        &format!(
            "{attributes} module Model;
            (* vig_node, vig_initial *) property Any; 1'b1; endproperty
            {members} endmodule"
        ),
        "environment.sva",
    )
}

#[test]
fn source_premises_retain_their_execution_category() {
    let persistent = load("persistent_environment", "", "").unwrap();
    assert_eq!(persistent.graph.contract().assumptions.len(), 1);
    assert!(persistent.graph.contract().sampled.is_empty());
    assert!(persistent.graph.contract().assumptions[0].source.is_some());
    TransitionSystem::with_expressions(
        &persistent.design.design,
        &persistent.graph.state_expressions(),
    )
    .unwrap();

    let sampled = load("sampled_environment", "", "").unwrap();
    assert!(sampled.graph.contract().assumptions.is_empty());
    assert_eq!(
        sampled.graph.contract().sampled[0].condition.name,
        "Enabled"
    );
    let initial = load("initial_environment", "", "").unwrap();
    assert!(initial.graph.contract().assumptions.is_empty());
    assert!(initial.graph.contract().sampled.is_empty());
}

#[test]
fn sampled_premises_use_old_values_only_on_matching_four_state_edges() {
    let loaded = load("sampled_environment", "", "").unwrap();
    let design = &loaded.design.design;
    let mut system =
        TransitionSystem::with_expressions(design, &loaded.graph.state_expressions()).unwrap();
    let premise = step_constraints(design, loaded.graph.contract(), &mut system).unwrap();
    let clock = system
        .inputs
        .iter()
        .find(|i| design.signal(i.signal).name == "clk")
        .unwrap()
        .clone();
    let enable = system
        .inputs
        .iter()
        .find(|i| design.signal(i.signal).name == "enable")
        .unwrap()
        .clone();
    // Encodings are (special, payload): 00=0, 01=1, 10=X, 11=Z.
    for (old_clock, new_clock, old_enable, new_enable, expected) in [
        (0u64, 1u64, 0u64, 1u64, Status::Unsat),
        (0, 1, 1, 0, Status::Sat),
        (0, 0, 0, 0, Status::Sat),
        (1, 0, 0, 0, Status::Sat),
        (2, 1, 0, 1, Status::Unsat),
        (0, 2, 0, 1, Status::Unsat),
        (2, 3, 0, 0, Status::Sat),
    ] {
        let f = &mut system.formula;
        let mut assertions = vec![premise.clone()];
        for (value, bits) in [
            (clock.before.clone(), old_clock),
            (clock.sampled.clone(), new_clock),
            (enable.before.clone(), old_enable),
            (enable.sampled.clone(), new_enable),
        ] {
            let payload = f.bits(1, bits & 1);
            let special = f.bits(1, bits >> 1);
            assertions.push(f.eq(value.payload(), payload));
            assertions.push(f.eq(value.special(), special));
        }
        let query = Query::new(&assertions, &[]).unwrap();
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let answer = Portfolio::new(config).unwrap().check(&query).unwrap();
            assert_eq!(
                answer.status, expected,
                "{backend:?}: {old_clock}->{new_clock}, enable {old_enable}->{new_enable}"
            );
        }
    }
}

#[test]
fn progress_is_bound_to_the_target_clock_not_an_unrelated_event() {
    let matched = load("progress_environment", "(* vig_target=\"Target\" *)", "").unwrap();
    assert!(matched.graph.contract().clock_progress.is_some());
    let other = load(
        "progress_environment",
        "(* vig_target=\"OtherTarget\" *)",
        "",
    )
    .unwrap();
    assert!(other.graph.contract().clock_progress.is_none());
    let no_target = load("progress_environment", "", "").unwrap();
    assert!(no_target.graph.contract().clock_progress.is_none());
}

#[test]
fn unsupported_source_forms_and_certificate_premises_are_rejected() {
    for top in [
        "unsupported_temporal_environment",
        "disabled_environment",
        "conditional_environment",
        "action_environment",
    ] {
        assert!(load(top, "", "").is_err(), "{top}");
    }
    for member in [
        "(* vig_assume *) property Cheat; 1'b0; endproperty",
        "(* vig_initial_assume *) property Cheat; 1'b0; endproperty",
        "always_comb assume (1'b0);",
        "initial assume (1'b0);",
    ] {
        assert!(load("sampled_environment", "", member).is_err(), "{member}");
    }
    assert!(load("progress_environment", "(* vig_clock_progress *)", "").is_err());
    assert!(
        load(
            "sampled_environment",
            "",
            "(* vig_require *) property Cheat; enable; endproperty"
        )
        .is_err()
    );
}
