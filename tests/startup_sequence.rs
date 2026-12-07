use serde_json::json;
use vigil::case::Case;
use vigil::ffi::CompileRequest;
use vigil::frontend::lower_with_startup;
use vigil::initialization::{Initialization, Sequence};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{InitialOptions, TransitionOptions, TransitionSystem};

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
    statuses_for(
        &request("startup_sequence"),
        sequence,
        Default::default(),
        expected,
    )
}

fn statuses_for(
    request: &CompileRequest,
    sequence: &Sequence,
    options: TransitionOptions,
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
    let mut system = TransitionSystem::with_options(&loaded.design.design, &expressions, options)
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
fn two_rising_edges_can_choose_opposite_active_orders_at_startup() {
    let mut req = request("startup_active_cut");
    req.source_files = vec![
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/startup_active_cut.sv"
        )
        .into(),
    ];
    // q goes 0→1→0. Seeing 0 twice requires old at the first edge
    // and new at the second. Sharing a schedule key would make this UNSAT.
    let seq: Sequence = serde_json::from_value(json!({"steps":[
        {"assume":"!clk && !q"}, {"assume":"clk && !capture"},
        {"assume":"!clk"}, {"assume":"clk && !capture"}
    ]}))
    .unwrap();
    assert_eq!(
        statuses_for(&req, &seq, Default::default(), "!q && !capture").unwrap(),
        (Status::Sat, Status::Unsat)
    );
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
fn first_startup_edge_samples_a_settled_four_state_decoder() {
    let sequence = serde_json::from_value(json!({
        "uninitialized": "symbolic_bits",
        "steps": [
            {"assume": "clk === 0 && data === 2'bxz"},
            {"assume": "clk === 1", "hold": ["data"]}
        ]
    }))
    .unwrap();
    let options = TransitionOptions {
        input_domain: vigil::symbolic::transition::InputDomain::FourState,
        ..Default::default()
    };
    assert_eq!(
        statuses_for(
            &request("startup_decoder"),
            &sequence,
            options,
            "sampled === 2'bxz"
        )
        .unwrap(),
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
fn startup_filters_on_internal_values_at_the_requested_boundary() {
    let mut seq: Sequence = serde_json::from_value(json!({
        "uninitialized":"symbolic_bits",
        "steps":[{"assume":"!clk && ready"}, {"assume":"clk"}]
    }))
    .unwrap();
    let check = |seq: &Sequence| {
        statuses_for(
            &request("startup_internal"),
            seq,
            Default::default(),
            "captured && !ready",
        )
        .unwrap()
    };
    assert_eq!(check(&seq), (Status::Sat, Status::Unsat));
    seq.steps[0].assume = "!clk".into();
    assert_eq!(check(&seq), (Status::Sat, Status::Sat));
    seq.steps[1].assume = "clk && ready".into();
    assert_eq!(check(&seq).0, Status::Unsat);
}

#[test]
fn startup_rejects_bad_names_temporal_expressions_and_storage_holds() {
    for bad in [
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

const PROOF: &str = r#"(* vig_target="Live" *) module Proof;
    (* vig_node, vig_initial *) property Ready; q <= 4'd10; endproperty
    (* vig_edge, vig_from="Ready", vig_to="Ready", vig_transitions="*" *)
    property Stay; 1'b1; endproperty
endmodule"#;

#[test]
fn bedrock_credit_fifo_startup_with_internal_ram_premise_reaches_an_empty_fifo() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for number in [288, 289, 304, 305] {
        let case = Case::read(&root.join(format!(
            "benchmark/Liveness/cases/LIV-{number:06}/vigil.toml"
        )))
        .unwrap();
        let Initialization::Sequence(sequence) = &case.initialization else {
            panic!("LIV-{number:06} requires a clocked reset");
        };
        assert_eq!(
            statuses_for(
                &case.request,
                sequence,
                case.transition_options(),
                "!rst && empty && items == 0"
            )
            .unwrap(),
            (Status::Sat, Status::Unsat),
            "LIV-{number:06}"
        );
    }
}

#[test]
fn upstream_autosva_fifo_and_bound_monitor_receive_the_clocked_reset() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for id in ["LIV-000351", "LIV-000352"] {
        let case = Case::read(
            &root
                .join("benchmark/Liveness/cases")
                .join(id)
                .join("vigil.toml"),
        )
        .unwrap();
        let Initialization::Sequence(sequence) = &case.initialization else {
            panic!("{id} requires a clocked reset");
        };
        assert_eq!(statuses_for(&case.request, sequence, case.transition_options(),
            "clk === 0 && rst_n === 1 && buffer_head_reg === 0 && buffer_tail_reg === 0 && buffer_val_reg === 0 && u_vigil_fifo_sva.fifo_transid_sampled === 0 && u_vigil_fifo_sva.fifo_transid_data_model === 0"
        ).unwrap(), (Status::Sat, Status::Unsat), "{id}");
    }
}

#[test]
fn fixed_startup_is_shared_by_direct_cli_and_agent_checks() {
    use std::os::unix::fs::PermissionsExt;
    let directory = tempfile::tempdir().unwrap();
    let mut initialization = toml::Value::try_from(sequence()).unwrap();
    initialization
        .as_table_mut()
        .unwrap()
        .insert("kind".into(), "sequence".into());
    std::fs::copy(
        &request("startup_proof").source_files[0],
        directory.path().join("design.sv"),
    )
    .unwrap();
    let config = json!({"version":1, "design":{"top":"startup_proof", "files":["design.sv"]},
        "clock":[{"signal":"clk"}], "verify":{"targets":["Live"]}, "initialization":initialization});
    let path = directory.path().join("vigil.toml");
    std::fs::write(&path, toml::to_string(&config).unwrap()).unwrap();
    let case = Case::read(&path).unwrap();
    let problem = case.task("Live".into()).unwrap();
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let result = vigil::reporting::coverage(
            &problem
                .check_coverage(PROOF, &Portfolio::new(config).unwrap())
                .unwrap(),
        );
        assert_eq!(result["verdict"], "Proven", "{backend:?}: {result}");
    }
    let proof = directory.path().join("proof.sva");
    std::fs::write(&proof, PROOF).unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_vigil"))
        .arg("--case")
        .arg(&path)
        .arg("--verify-abstraction")
        .arg("--certificate")
        .arg(&proof)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let direct: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    // The transport submits only a proof. Startup belongs to the prepared task,
    // even if the original case configuration is changed before the session.
    let mut impossible = config;
    impossible["initialization"]["steps"][0]["assume"] = json!("1'b0");
    std::fs::write(&path, toml::to_string(&impossible).unwrap()).unwrap();
    std::fs::create_dir(directory.path().join("tools")).unwrap();
    let executable = directory.path().join("tools/mock-codex");
    std::fs::write(
        &executable,
        format!(
            "#!/bin/sh\nset -eu\ncat >/dev/null\ncat > candidate.txt <<'PROOF'\n{PROOF}\nPROOF\n"
        ),
    )
    .unwrap();
    std::fs::set_permissions(&executable, std::fs::Permissions::from_mode(0o700)).unwrap();
    let agent = vigil::llm::Config::default()
        .with_executable(&executable)
        .unwrap();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let report = serde_json::to_value(
        vigil::llm::session::run(
            "Propose an abstraction graph; the host checks coverage only.",
            &agent,
            &mut |source| match problem.check_coverage(source, &solver) {
                Ok(report) => vigil::llm::session::CheckResult {
                    accepted: report.verdict == vigil::verification::Verdict::Proven,
                    feedback: vigil::reporting::coverage(&report),
                },
                Err(error) => vigil::llm::session::CheckResult {
                    accepted: false,
                    feedback: json!({"error":error}),
                },
            },
            std::path::Path::new(env!("CARGO_BIN_EXE_vigil")),
            &directory.path().join("agent-run"),
            1,
        )
        .unwrap(),
    )
    .unwrap();
    assert!(report["agent_error"].is_null(), "{report}");
    assert_eq!(report["accepted"], true, "{report}");
    assert_eq!(
        report["final_check"]["feedback"]["conditional_on"]["initialization"],
        direct["conditional_on"]["initialization"]
    );
    let case = Case::read(&path).unwrap();
    let problem = case.task("Live".into()).unwrap();
    let result = problem
        .check_coverage(
            PROOF,
            &Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap(),
        )
        .unwrap();
    assert_eq!(
        result.verdict,
        vigil::verification::Verdict::InconsistentInitial
    );
}
