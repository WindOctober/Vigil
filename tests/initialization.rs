use vigil::ffi::CompileRequest;
mod common;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{
    InitialOptions, Initialization, InitializationSource, TransitionSystem, Uninitialized,
};

#[derive(Default)]
struct Setup<'a> {
    parameters: &'a [&'a str],
    policy: Uninitialized,
    reset: Option<&'a str>,
    frames: &'a [&'a str],
    boundary: Option<&'a str>,
    stable_inputs: bool,
}

fn request(top: &str) -> CompileRequest {
    CompileRequest {
        source_files: vec![format!(
            "{}/tests/fixtures/initialization.sv",
            env!("CARGO_MANIFEST_DIR")
        )],
        top_modules: vec![top.into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    }
}

fn prepare(
    top: &str,
    predicate: &str,
    setup: &Setup<'_>,
    rtl: &str,
) -> (
    vigil::frontend::LoweredModel,
    TransitionSystem,
    InitialOptions,
) {
    let mut model = format!(
        "module Model; (* vig_node, vig_initial *) property Expected; {predicate}; endproperty"
    );
    for (i, expression) in setup.frames.iter().enumerate() {
        model.push_str(&format!(
            "(* vig_node *) property F{i}; {expression}; endproperty"
        ));
    }
    if let Some(expression) = setup.boundary {
        model.push_str(&format!(
            "(* vig_node *) property Boundary; {expression}; endproperty"
        ));
    }
    model.push_str("\nendmodule\n");
    let mut request = request(top);
    request.parameters = setup.parameters.iter().map(|p| (*p).to_owned()).collect();
    let loaded = common::lower(
        &request,
        &model,
        "initialization.sva",
        Some(&common::rtl(rtl)),
    )
    .unwrap();
    let expressions: Vec<_> = loaded.graph.nodes().iter().map(|n| n.predicate).collect();
    let system = TransitionSystem::with_expressions(&loaded.design.design, &expressions).unwrap();
    let options = InitialOptions {
        uninitialized: setup.policy,
        after_reset: setup.reset.map(|name| {
            loaded
                .design
                .design
                .signals()
                .iter()
                .find(|s| s.name == name)
                .unwrap()
                .id
        }),
        sequence: expressions[1..1 + setup.frames.len()].to_vec(),
        sequence_holds: vec![],
        assumptions: if setup.boundary.is_some() {
            vec![*expressions.last().unwrap()]
        } else {
            vec![]
        },
        stable_event_inputs: setup.stable_inputs,
        reset_active_level: None,
    };
    (loaded, system, options)
}

fn check(
    top: &str,
    predicate: &str,
    setup: &Setup<'_>,
    rtl: &str,
) -> (Status, Status, Initialization) {
    let (loaded, mut system, options) = prepare(top, predicate, setup, rtl);
    let initial = system
        .initial_state(&loaded.design.design, &options)
        .unwrap();
    let value = system.pre_expressions[&loaded.graph.nodes()[0].predicate].clone();
    let expected = system.formula.is_true(value);
    let wrong = system.formula.not(expected);
    let mut statuses = None;
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        let nonempty = solver
            .check(&Query::new(std::slice::from_ref(&initial.predicate), &[]).unwrap())
            .unwrap()
            .status;
        let escape = solver
            .check(&Query::new(&[initial.predicate.clone(), wrong.clone()], &[]).unwrap())
            .unwrap()
            .status;
        if let Some(previous) = statuses {
            assert_eq!((nonempty, escape), previous, "{backend:?}");
        }
        statuses = Some((nonempty, escape));
    }
    let (nonempty, escape) = statuses.unwrap();
    (nonempty, escape, initial.information)
}

fn proves(top: &str, predicate: &str, setup: &Setup<'_>, rtl: &str) {
    let (domain, escape, _) = check(top, predicate, setup, rtl);
    assert_eq!(
        (domain, escape),
        (Status::Sat, Status::Unsat),
        "{top}: {predicate}"
    );
}

#[test]
fn defaults_and_source_initializers_remain_distinct_from_reset_execution() {
    proves(
        "declaration_defaults",
        "q === 4'bxxxx && b === 0 && explicit_value === 4'ha",
        &Setup::default(),
        "",
    );
    assert_eq!(
        check("declaration_defaults", "q === 0", &Setup::default(), "").1,
        Status::Sat
    );
    for (top, predicate) in [
        ("partial_reset", "q === 4'bxxxx && r === 6"),
        ("runtime_reset", "q === 4'bxxxx"),
        ("synchronous_reset", "q === 4'bxxxx"),
        ("reset_domains", "a === 1'bx && b === 1'bx"),
    ] {
        proves(top, predicate, &Setup::default(), "");
        let info = check(top, predicate, &Setup::default(), "").2;
        assert_eq!(info.source, InitializationSource::Declarations);
        assert!(
            info.warnings
                .iter()
                .any(|w| w.contains("No reset execution is assumed"))
        );
    }
}

#[test]
fn source_initial_assignments_and_assumptions_preserve_execution_order() {
    proves("executable_initial", "q === 1", &Setup::default(), "");
    assert_eq!(
        check("executable_initial", "q === 1'bx", &Setup::default(), "").1,
        Status::Sat
    );
    proves(
        "initial_statements",
        "q === 7 && copied === 3 && branch === 3",
        &Setup::default(),
        "initial Choice: assume (choose === 0);",
    );
    proves(
        "initial_order",
        "q === 2 && rst_n === 0",
        &Setup::default(),
        "",
    );
    assert_eq!(
        check(
            "declaration_defaults",
            "1'b1",
            &Setup::default(),
            "initial Impossible: assume (!$isunknown(q));"
        )
        .0,
        Status::Unsat
    );
}

#[test]
fn symbolic_policy_does_not_discard_explicit_source_initialization() {
    let setup = Setup {
        policy: Uninitialized::SymbolicBits,
        ..Default::default()
    };
    proves(
        "declaration_defaults",
        "!$isunknown(q) && explicit_value === 4'ha",
        &setup,
        "",
    );
    for predicate in ["q === 0", "b === 0", "q === 4'bxxxx"] {
        assert_eq!(
            check("declaration_defaults", predicate, &setup, "").1,
            Status::Sat
        );
    }
    proves("executable_initial", "q === 1", &setup, "");
}

#[test]
fn explicit_low_level_reset_prefix_preserves_partial_and_runtime_reset_values() {
    let setup = Setup {
        reset: Some("rst_n"),
        policy: Uninitialized::SymbolicBits,
        ..Default::default()
    };
    proves(
        "reset_low",
        "q === 4'ha && flag === 1 && untouched === 5 && rst_n === 1",
        &setup,
        "",
    );
    proves("partial_reset", "q === 0 && r === 6", &setup, "");
    proves("runtime_reset", "q === d", &setup, "");
    assert_eq!(check("runtime_reset", "q === 0", &setup, "").1, Status::Sat);
    let high = Setup {
        reset: Some("rst"),
        ..Default::default()
    };
    proves("reset_high", "q === 6 && rst === 0", &high, "");
    let conflict = Setup {
        boundary: Some("q === 3"),
        ..setup
    };
    assert_eq!(check("reset_low", "1'b1", &conflict, "").0, Status::Unsat);
}

const COUNTER_SEQUENCE: &[&str] = &[
    "clk == 0 && rst == 1 && data == 5",
    "clk == 1 && rst == 1 && data == 5",
    "clk == 0 && rst == 1 && data == 5",
    "clk == 0 && rst == 0 && data == 5",
    "clk == 1 && rst == 0 && data == 5",
];

#[test]
fn synchronous_multicycle_prefixes_and_boundary_constraints_share_the_initial_api() {
    let setup = Setup {
        frames: COUNTER_SEQUENCE,
        policy: Uninitialized::SymbolicBits,
        stable_inputs: true,
        ..Default::default()
    };
    proves("protocol_counter", "q == 6 && rst == 0", &setup, "");
    assert_eq!(
        check("protocol_counter", "q == 6", &setup, "")
            .2
            .protocol_steps,
        4
    );
    assert_eq!(
        check("protocol_counter", "untouched == 0", &setup, "").1,
        Status::Sat
    );
    let setup = Setup {
        boundary: Some("untouched == 3"),
        ..setup
    };
    proves("protocol_counter", "q == 6 && untouched == 3", &setup, "");
    let setup = Setup {
        boundary: Some("q == 5"),
        ..setup
    };
    assert_eq!(
        check("protocol_counter", "1'b1", &setup, "").0,
        Status::Unsat
    );
}

#[test]
fn multiple_reset_domains_keep_explicit_prefix_order() {
    let frames = [
        "clk === 0 && ra_n === 1 && rb_n === 1",
        "clk === 0 && ra_n === 0 && rb_n === 1",
        "clk === 0 && ra_n === 0 && rb_n === 0",
        "clk === 0 && ra_n === 1 && rb_n === 0",
        "clk === 0 && ra_n === 1 && rb_n === 1",
    ];
    proves(
        "reset_domains",
        "a === 0 && b === 1",
        &Setup {
            frames: &frames,
            ..Default::default()
        },
        "",
    );
}

#[test]
fn malformed_or_inconsistent_prefixes_are_not_guessed_away() {
    let bad_data = [
        "clk == 0 && rst == 1 && data == 5",
        "clk == 1 && rst == 1 && data == 7",
    ];
    let setup = Setup {
        frames: &bad_data,
        stable_inputs: true,
        ..Default::default()
    };
    assert_eq!(
        check("protocol_counter", "1'b1", &setup, "").0,
        Status::Unsat
    );
    let setup = Setup {
        frames: &["1'b1"],
        ..Default::default()
    };
    let (loaded, mut system, options) = prepare("protocol_counter", "1'b1", &setup, "");
    assert!(
        system
            .initial_state(&loaded.design.design, &options)
            .is_err()
    );
    // Boundary zero observes q: the two-state RTL default is 0, whereas
    // symbolic unspecified storage admits 5. Neither predicate assigns q.
    let setup = Setup {
        frames: &["!clk && q == 5", "!clk"],
        ..Default::default()
    };
    assert_eq!(
        check("protocol_counter", "1'b1", &setup, "").0,
        Status::Unsat
    );
    proves(
        "protocol_counter",
        "q == 5",
        &Setup {
            policy: Uninitialized::SymbolicBits,
            ..setup
        },
        "",
    );
    let setup = Setup {
        frames: COUNTER_SEQUENCE,
        reset: Some("rst"),
        ..Default::default()
    };
    let (loaded, mut system, options) = prepare("protocol_counter", "1'b1", &setup, "");
    assert!(
        system
            .initial_state(&loaded.design.design, &options)
            .is_err()
    );
    let missing: Vec<_> = COUNTER_SEQUENCE
        .iter()
        .map(|s| s.replace("rst == 1", "rst == 0"))
        .collect();
    let frames: Vec<_> = missing.iter().map(String::as_str).collect();
    assert_eq!(
        check(
            "protocol_counter",
            "q == 6",
            &Setup {
                frames: &frames,
                policy: Uninitialized::SymbolicBits,
                ..Default::default()
            },
            ""
        )
        .1,
        Status::Sat
    );
}

#[test]
fn separately_constructed_initial_images_have_independent_history_witnesses() {
    let frames = [
        "clk == 0 && rst == 0",
        "clk == 1 && rst == 0",
        "clk == 0 && rst == 0",
        "clk == 1 && rst == 0",
    ];
    let setup = Setup {
        frames: &frames,
        policy: Uninitialized::SymbolicBits,
        ..Default::default()
    };
    let (loaded, mut system, mut options) = prepare("protocol_counter", "1'b1", &setup, "");
    let twice = system
        .initial_state(&loaded.design.design, &options)
        .unwrap();
    options.sequence.truncate(2);
    let once = system
        .initial_state(&loaded.design.design, &options)
        .unwrap();
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        assert_eq!(
            solver
                .check(
                    &Query::new(&[once.predicate.clone(), twice.predicate.clone()], &[]).unwrap()
                )
                .unwrap()
                .status,
            Status::Sat
        );
    }
}

#[test]
fn source_initialization_rejects_races_nba_and_time_zero_scheduling() {
    for (top, reason) in [
        ("initial_cross_race", "cross-process"),
        ("initial_write_race", "multiple initial writers"),
        ("initial_nba", "nonblocking"),
        ("initial_delay", "unsupported timing Delay"),
        ("initial_comb_read", "combinational logic"),
    ] {
        let error = match vigil::frontend::lower(&request(top)) {
            Ok(lowered) => TransitionSystem::from_design(&lowered.design)
                .unwrap_err()
                .to_string(),
            Err(error) => error.to_string(),
        };
        assert!(error.contains(reason), "{top}: {error}");
    }
}

#[test]
fn original_sby_fibonacci_initialization_is_preserved_on_all_backends() {
    let mut input = request("fib");
    input.source_files = vec![
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/benchmark/Liveness/symbiyosys/upstream/docs/examples/demos/fib.sv"
        )
        .into(),
    ];
    let design = vigil::frontend::lower(&input).unwrap().design;
    for policy in [Uninitialized::LanguageDefault, Uninitialized::SymbolicBits] {
        let mut system = TransitionSystem::from_design(&design).unwrap();
        let initial = system
            .initial_state(
                &design,
                &InitialOptions {
                    uninitialized: policy,
                    ..Default::default()
                },
            )
            .unwrap();
        let mut expected = system.formula.boolean(true);
        for name in ["busy", "done"] {
            let update = system
                .updates
                .iter()
                .find(|u| design.signal(u.signal).name == name)
                .unwrap();
            let zero = system.formula.logic_known(1, 0, false);
            let equal = system.formula.same_value(update.before.clone(), zero);
            expected = system.formula.and(expected, equal);
        }
        let wrong = system.formula.not(expected);
        for backend in Backend::ALL {
            let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
            config.backends = vec![backend];
            let solver = Portfolio::new(config).unwrap();
            for (roots, status) in [
                (vec![initial.predicate.clone()], Status::Sat),
                (
                    vec![initial.predicate.clone(), wrong.clone()],
                    Status::Unsat,
                ),
            ] {
                assert_eq!(
                    solver
                        .check(&Query::new(&roots, &[]).unwrap())
                        .unwrap()
                        .status,
                    status,
                    "{backend:?}"
                );
            }
        }
    }
}

#[test]
fn random_initial_memory_uses_independent_known_words_only_in_selected_arms() {
    for (mode, predicate, draws, escape) in [
        (
            "none",
            "mem[0] === 32'bx && mem[1] === 32'bx",
            0,
            Status::Unsat,
        ),
        ("random", "mem[0] == 32'd0", 2, Status::Sat),
        ("random", "mem[0] == mem[1]", 2, Status::Sat),
        ("random", "!$isunknown({mem[0], mem[1]})", 2, Status::Unsat),
        ("replicated", "mem[0] == 32'd0", 1, Status::Sat),
        ("replicated", "!$isunknown(mem[0])", 1, Status::Unsat),
    ] {
        let setup = Setup {
            parameters: &[&format!(r#"SimInit="{mode}""#)],
            ..Default::default()
        };
        let (nonempty, actual, init) = check("random_sram", predicate, &setup, "");
        assert_eq!(
            (nonempty, actual),
            (Status::Sat, escape),
            "{mode}: {predicate}"
        );
        assert_eq!(init.symbolic_random_initial_draws, draws);
        assert_eq!(
            init.warnings
                .iter()
                .any(|w| w.contains(&format!("{draws} source-initial $urandom()"))),
            draws > 0
        );
    }
}

#[test]
fn random_draw_count_tracks_the_selected_initial_policy_not_the_probe() {
    let (model, mut system, mut options) = prepare(
        "random_sram",
        "1'b1",
        &Setup::default(),
        "logic gate; int word;
         initial begin
             word = $isunknown(gate) ? 0 : $urandom();
             if (!$isunknown(gate) && $urandom()) word++;
         end",
    );
    for (policy, draws) in [
        (Uninitialized::LanguageDefault, 0),
        (Uninitialized::SymbolicBits, 2),
    ] {
        options.uninitialized = policy;
        let initial = system
            .initial_state(&model.design.design, &options)
            .unwrap();
        assert_eq!(initial.information.symbolic_random_initial_draws, draws);
    }
}

#[test]
fn initial_parameter_assertion_requires_static_truth() {
    for (condition, valid) in [
        ("8 == (1 << 3)", true),
        ("8 == 4", false),
        ("sig == 0", false),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("dut.sv");
        std::fs::write(
            &path,
            format!(
                r#"module dut(input bit sig);
            initial assert ({condition}) else $fatal(1, "bad"); endmodule"#
            ),
        )
        .unwrap();
        let mut req = request("dut");
        req.source_files = vec![path.display().to_string()];
        let d = vigil::frontend::lower(&req).unwrap().design;
        let result = TransitionSystem::from_design(&d);
        if valid {
            result.unwrap();
        } else {
            let err = result.unwrap_err().to_string();
            assert!(
                err.contains("unsupported initial assertion actions or kind"),
                "{condition}: {err}"
            );
        }
    }
}
