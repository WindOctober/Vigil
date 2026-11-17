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
            allow_hierarchical_const: false,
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
fn sampled_premises_use_old_values_only_on_matching_four_state_edges() {
    let loaded = load("sampled_environment", "", "").unwrap();
    let design = &loaded.design.design;
    let mut system = TransitionSystem::with_options(
        design,
        &loaded.graph.state_expressions(),
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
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
fn single_sample_implication_matches_only_definitely_true_antecedents() {
    let loaded = load("guarded_sampled_environment", "", "").unwrap();
    let design = &loaded.design.design;
    let mut system = TransitionSystem::with_options(
        design,
        &loaded.graph.state_expressions(),
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let premise = step_constraints(design, loaded.graph.contract(), &mut system).unwrap();
    for guard in 0..4 {
        for enable in 0..4 {
            let mut assertions = vec![premise.clone()];
            for input in &system.inputs {
                let name = design.signal(input.signal).name.as_str();
                for (after, value) in [(false, input.before.clone()), (true, input.sampled.clone())]
                {
                    let bits = match name {
                        "clk" => u64::from(after),
                        "guard" => {
                            if after {
                                1
                            } else {
                                guard
                            }
                        }
                        "enable" => {
                            if after {
                                0
                            } else {
                                enable
                            }
                        }
                        _ => unreachable!(),
                    };
                    let payload = system.formula.bits(1, bits & 1);
                    let special = system.formula.bits(1, bits >> 1);
                    assertions.push(system.formula.eq(value.payload(), payload));
                    assertions.push(system.formula.eq(value.special(), special));
                }
            }
            let expected = if guard == 1 && enable != 1 {
                Status::Unsat
            } else {
                Status::Sat
            };
            for backend in Backend::ALL {
                let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
                config.backends = vec![backend];
                assert_eq!(
                    Portfolio::new(config)
                        .unwrap()
                        .check(&Query::new(&assertions, &[]).unwrap())
                        .unwrap()
                        .status,
                    expected,
                    "{backend:?}: antecedent={guard}, consequent={enable}"
                );
            }
        }
    }
}

#[test]
fn temporal_premises_are_preserved_independently_of_target_selection() {
    let matched = load("progress_environment", "(* vig_target=\"Target\" *)", "").unwrap();
    let other = load(
        "progress_environment",
        "(* vig_target=\"OtherTarget\" *)",
        "",
    )
    .unwrap();
    let no_target = load("progress_environment", "", "").unwrap();
    assert!(!matched.graph.contract().temporal.is_empty());
    assert_eq!(
        matched.graph.contract().temporal,
        other.graph.contract().temporal
    );
    assert_eq!(
        matched.graph.contract().temporal,
        no_target.graph.contract().temporal
    );
    let retained = load("unsupported_temporal_environment", "", "").unwrap();
    assert!(!retained.graph.contract().temporal.is_empty());
    assert!(retained.graph.contract().sampled.is_empty());
}

#[test]
fn unsupported_source_forms_and_certificate_premises_are_rejected() {
    for top in ["conditional_environment", "action_environment"] {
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
