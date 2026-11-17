mod common;

use std::path::Path;
use vigil::case::Case;
use vigil::initialization::InitialState;
use vigil::solver::{Config, Portfolio};

fn case() -> Case {
    Case::read(Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/cases/LIV-000422/case.json"
    )))
    .unwrap()
}

#[test]
fn configured_reset_computes_the_initial_state_from_rtl_on_every_backend() {
    use vigil::solver::{Backend, Query, Status};
    use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
    use vigil::vir::SignalStorage;

    let case = case();
    for seed in [1, 2] {
        let mut source = common::rtl("");
        if seed == 2 {
            source.replacements.push((
                "lfsr_q <= DefaultSeedLocal;".into(),
                "lfsr_q <= LfsrDw'(2);".into(),
            ));
        }
        let loaded = common::lower(
            &case.request,
            common::lfsr_model(),
            "model.sva",
            Some(&source),
        )
        .unwrap();
        let design = &loaded.design.design;
        let q = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_q")
            .unwrap();
        assert!(matches!(
            q.storage,
            SignalStorage::Variable {
                initializer: None,
                ..
            }
        ));
        let InitialState::AfterReset {
            signal,
            active_level,
        } = case.initialization.resolve(design).unwrap()
        else {
            panic!("missing configured reset")
        };
        let mut system =
            TransitionSystem::with_expressions(design, &loaded.graph.state_expressions()).unwrap();
        let options = InitialOptions {
            after_reset: Some(signal),
            reset_active_level: Some(active_level),
            assumptions: loaded
                .graph
                .contract()
                .assumptions
                .iter()
                .map(|c| c.expression)
                .collect(),
            ..Default::default()
        };
        let initial = system.initial_state(design, &options).unwrap();
        let state = system
            .updates
            .iter()
            .find(|u| u.signal == q.id)
            .unwrap()
            .before
            .clone();
        let reset = system
            .inputs
            .iter()
            .find(|i| i.signal == signal)
            .unwrap()
            .before
            .clone();
        let expected = system.formula.logic_known(8, seed, false);
        let released = system.formula.logic_known(1, 1, false);
        let seed_matches = system.formula.same_value(state, expected);
        let reset_matches = system.formula.same_value(reset, released);
        let both = system.formula.and(seed_matches, reset_matches);
        let wrong = system.formula.not(both);
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let solver = Portfolio::new(config).unwrap();
            assert_eq!(
                solver
                    .check(&Query::new(std::slice::from_ref(&initial.predicate), &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Sat,
                "{backend:?}"
            );
            assert_eq!(
                solver
                    .check(&Query::new(&[initial.predicate.clone(), wrong.clone()], &[]).unwrap())
                    .unwrap()
                    .status,
                Status::Unsat,
                "{backend:?}, seed={seed}"
            );
        }
        assert!(
            system
                .initial_state(
                    design,
                    &InitialOptions {
                        reset_active_level: Some(!active_level),
                        ..options.clone()
                    }
                )
                .is_err()
        );
        let data = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_en_i")
            .unwrap()
            .id;
        assert!(
            system
                .initial_state(
                    design,
                    &InitialOptions {
                        after_reset: Some(data),
                        ..options
                    }
                )
                .is_err()
        );
    }
}
