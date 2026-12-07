use clap::Parser;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vigil::ffi::CompileRequest;

#[derive(Debug, Parser)]
#[command(
    version,
    about = "Lower SystemVerilog through Slang into VIR and validate abstraction-model inputs"
)]
struct Cli {
    /// SystemVerilog source file.
    #[arg(
        value_name = "SOURCE.sv",
        required_unless_present = "case",
        conflicts_with = "case"
    )]
    source: Option<PathBuf>,

    /// Abstraction graph encoded as annotated SVA property declarations.
    #[arg(
        value_name = "MODEL.sva",
        required_unless_present = "case",
        conflicts_with = "case"
    )]
    model: Option<PathBuf>,

    /// Versioned vigil.toml manifest; certificates are generated as run artifacts.
    #[arg(long, conflicts_with_all = ["includes", "defines", "tops", "parameters", "show_transitions", "check_transition"])]
    case: Option<PathBuf>,

    /// Root for generated case-run reports and checked certificates.
    #[arg(long, default_value = "../var/vigil", requires = "case")]
    output_dir: PathBuf,

    /// Include search directory; may be repeated.
    #[arg(short = 'I', long = "include", value_name = "DIR")]
    includes: Vec<PathBuf>,

    /// Preprocessor definition in NAME or NAME=VALUE form; may be repeated.
    #[arg(short = 'D', long = "define", value_name = "MACRO")]
    defines: Vec<String>,

    /// Top-level module; may be repeated.
    #[arg(long = "top", value_name = "MODULE")]
    tops: Vec<String>,

    /// Top-level parameter override; may be repeated.
    #[arg(short = 'G', long = "parameter", value_name = "NAME=VALUE")]
    parameters: Vec<String>,

    /// Allow hierarchical references in elaboration-time constant expressions.
    #[arg(long, conflicts_with = "case")]
    allow_hierarchical_const: bool,

    /// Interpret ordinary undriven nets as IEEE Z or per-step symbolic known bits.
    #[arg(long, value_enum, default_value = "ieee", conflicts_with = "case")]
    undriven_nets: vigil::symbolic::transition::UndrivenNets,

    /// Override the running reset contract (startup remains unchanged).
    #[arg(long, value_enum)]
    reset_mode: Option<vigil::symbolic::transition::ResetMode>,

    /// External input domain; internal RTL types and initialization are unchanged.
    #[arg(long, value_enum, default_value = "two-state", conflicts_with = "case")]
    input_domain: vigil::symbolic::transition::InputDomain,

    /// Check transition consistency with the native three-solver portfolio (not a property proof).
    #[arg(long)]
    check_transition: bool,

    /// Display numbered concrete transitions and their shared symbolic update formulas.
    #[arg(long)]
    show_transitions: bool,

    /// Clock input name or JSON clock contract; cases specify clocks in their configuration.
    #[arg(long = "clock", value_name = "SIGNAL_OR_JSON", conflicts_with = "case",
        required_if_eq_any = [
            ("check_transition", "true"), ("show_transitions", "true")])]
    clocks: Vec<vigil::symbolic::transition::ClockSpec>,

    /// Prove initial and successor coverage of the abstraction graph (not liveness).
    #[arg(long)]
    verify_abstraction: bool,

    /// Check graph coverage against a fixed configuration (not the target property).
    #[arg(long, requires_all = ["case", "verify_abstraction"])]
    certificate: Option<PathBuf>,

    /// Display fixed AP bindings and the original Spot PSL; no RTL property is proved.
    #[arg(long, requires = "case", conflicts_with_all = ["certificate", "verify_abstraction", "check_reduction", "propose_reduction"])]
    describe_logic: bool,

    /// Check an agent's history definitions and GF/FG reduction, not RTL liveness.
    #[arg(long, value_name = "REDUCTION.json", requires = "case", conflicts_with_all = ["certificate", "verify_abstraction"])]
    check_reduction: Option<PathBuf>,

    /// Ask Codex to propose and refine a checked logical reduction, not an RTL proof.
    #[arg(long, requires = "case", conflicts_with_all = ["certificate", "verify_abstraction", "check_reduction"])]
    propose_reduction: bool,

    /// Generate a reduction, then run a graph agent to check RTL liveness.
    #[arg(long, requires="case", conflicts_with_all=["describe_logic","propose_reduction","verify_abstraction","check_reduction"])]
    prove: bool,

    /// Replay a graph against the independently checked logical reduction.
    #[arg(long, value_name = "GRAPH.sva", requires = "check_reduction")]
    check_proof: Option<PathBuf>,

    /// Replay temporal lemma certificates and check their joint consequence on the fixed case.
    #[arg(long, value_name="BUNDLE.json", requires="case", conflicts_with_all=["check_reduction","prove","propose_reduction","describe_logic","verify_abstraction","certificate"])]
    check_composition: Option<PathBuf>,

    /// Maximum candidate checks during logical reduction search.
    #[arg(long, default_value_t = 16, requires = "case", value_parser = clap::value_parser!(u32).range(1..))]
    reduction_checks: u32,

    /// Select one of the case's configured targets for logical reduction.
    #[arg(long, requires = "case", conflicts_with = "lemma_target")]
    logic_target: Option<String>,

    /// Select an auxiliary or intermediate RTL/lemma assertion for standalone lemma development
    /// (never establishes the case's configured goal; assemble a composition bundle for final proof).
    #[arg(long, value_name = "NAME", requires = "case", conflicts_with_all = ["logic_target", "prove", "check_composition", "certificate", "verify_abstraction"])]
    lemma_target: Option<String>,

    /// Read-only temporal lemma declarations (`vig_temporal_lemma`) for standalone lemma checking.
    #[arg(long, value_name = "LEMMAS.sva", requires = "case", conflicts_with_all = ["prove", "check_composition", "certificate", "verify_abstraction"])]
    lemmas: Option<PathBuf>,

    /// Conditionally assume a named RTL assertion or temporal lemma during iterative leaf checking
    /// (never sets property_proved=true; final soundness requires --check-composition).
    #[arg(long = "assume-lemma", value_name = "NAME", requires = "case", conflicts_with_all = ["prove", "check_composition", "certificate", "verify_abstraction"])]
    assume_lemmas: Vec<String>,

    /// Select nuXmv for temporal checks (default: VIGIL_NUXMV_BIN).
    #[arg(long, requires = "case", conflicts_with = "spot", value_name = "PATH")]
    nuxmv: Option<PathBuf>,

    /// Select Spot ltlfilt for temporal checks (default: VIGIL_SPOT_BIN).
    #[arg(long, requires = "case")]
    spot: Option<PathBuf>,

    /// Wall-clock limit for a portfolio query, including formula construction in workers.
    #[arg(long, default_value_t = 30_000, value_parser = clap::value_parser!(u64).range(1..))]
    solver_timeout_ms: u64,

    /// Save native RTL proof queries as replayable SMT-LIB (potentially large).
    #[arg(long, requires = "check_proof", value_name = "DIR")]
    smt_dir: Option<PathBuf>,
}

fn input_path(path: &Path, extension: &str) -> Result<PathBuf, String> {
    if path.extension().and_then(|value| value.to_str()) != Some(extension) {
        return Err(format!("expected a .{extension} file: {}", path.display()));
    }
    if !path.is_file() {
        return Err(format!("input is not a regular file: {}", path.display()));
    }
    path.canonicalize()
        .map_err(|error| format!("cannot resolve {}: {error}", path.display()))
}

fn run(cli: Cli) -> Result<ExitCode, String> {
    if cli.case.is_some() {
        return run_case(&cli);
    }
    let options = vigil::symbolic::transition::TransitionOptions {
        input_domain: cli.input_domain,
        undriven_nets: cli.undriven_nets,
        reset_mode: cli.reset_mode.unwrap_or_default(),
        ..Default::default()
    };
    let source = input_path(cli.source.as_ref().ok_or("missing source")?, "sv")?;
    let model = input_path(cli.model.as_ref().ok_or("missing model")?, "sva")?;
    let model_text = std::fs::read_to_string(&model)
        .map_err(|error| format!("cannot read {}: {error}", model.display()))?;
    let include_dirs = cli
        .includes
        .iter()
        .map(|include| {
            if !include.is_dir() {
                return Err(format!(
                    "include directory does not exist: {}",
                    include.display()
                ));
            }
            include
                .canonicalize()
                .map_err(|error| format!("cannot resolve {}: {error}", include.display()))
                .map(|path| path.to_string_lossy().into_owned())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let request = CompileRequest {
        allow_hierarchical_const: cli.allow_hierarchical_const,
        source_files: vec![source.to_string_lossy().into_owned()],
        include_dirs,
        defines: cli.defines,
        top_modules: cli.tops,
        parameters: cli.parameters,
    };
    let result = vigil::frontend::lower_with_model(&request, &model_text, &model.to_string_lossy())
        .map_err(|error| format!("Slang-to-VIR conversion failed: {error}"))?;
    for diagnostic in &result.design.diagnostics {
        eprintln!("{diagnostic}");
    }
    if cli.check_transition || cli.show_transitions {
        let expressions = result.graph.state_expressions();
        let mut system = vigil::symbolic::transition::TransitionSystem::with_clocks(
            &result.design.design,
            &expressions,
            options.clone(),
            &cli.clocks,
        )
        .map_err(|error| format!("transition construction failed: {error}"))?;
        if cli.show_transitions {
            print!("{}", system.describe_transitions(&result.design.design));
        }
        if cli.check_transition {
            use vigil::solver::{Config, Portfolio, Query, Status};
            let (_, schedule) = system.clock_constraints();
            let query = Query::new(&[system.relation, schedule], &[]).map_err(|e| e.to_string())?;
            let mut config = Config::new(std::env::current_exe().map_err(|e| e.to_string())?);
            config.timeout = std::time::Duration::from_millis(cli.solver_timeout_ms);
            let answer = Portfolio::new(config)
                .and_then(|p| p.check(&query))
                .map_err(|e| e.to_string())?;
            for attempt in &answer.attempts {
                eprintln!(
                    "{}: {:?} ({:?}) {} {}",
                    attempt.backend.name(),
                    attempt.status,
                    attempt.elapsed,
                    attempt.version,
                    attempt.diagnostic
                );
            }
            println!(
                "Transition consistency: {:?}; atomic settled-input steps; not a property proof",
                answer.status
            );
            if answer.status != Status::Sat {
                return Ok(ExitCode::from(2));
            }
        }
    }
    println!(
        "Loaded abstraction {}: {} nodes, {} edges (not yet proved)",
        result.graph.name(),
        result.graph.nodes().len(),
        result.graph.edges().len()
    );
    let contract = result.graph.contract();
    if let Some(target) = contract.target {
        println!(
            "Target: {}; {} persistent assumptions, {} sampled assumptions, {} checked configuration requirements; deferred temporal premises: {}",
            result.design.design.property(target).name,
            contract.assumptions.len(),
            contract.sampled.len(),
            contract.requirements.len(),
            contract.temporal.len()
        );
    }
    if cli.verify_abstraction {
        use vigil::solver::{Config, Portfolio, Status};
        use vigil::verification::{Obligation, Verdict};
        let mut config = Config::new(std::env::current_exe().map_err(|e| e.to_string())?);
        config.timeout = std::time::Duration::from_millis(cli.solver_timeout_ms);
        let solver = Portfolio::new(config).map_err(|e| e.to_string())?;
        let report = vigil::verification::verify(
            &result.design.design,
            &result.graph,
            vigil::initialization::InitialState::Auto,
            &cli.clocks,
            options,
            &solver,
        )
        .map_err(|e| e.to_string())?;
        print_initialization(&report);
        println!(
            "Initial boundary: {:?}; persistent assumptions: {:?}; sampled assumptions: {:?}",
            report.initial_state, report.persistent_assumptions, report.sampled_assumptions
        );
        for check in &report.checks {
            if let Some(transition) = check.transition {
                print!("[{transition}] ");
            }
            println!(
                "{}: {} ({:?}, {:?})",
                check.name,
                check.outcome(),
                check.answer.status,
                check.answer.winner
            );
            if check.answer.status == Status::Sat
                && matches!(
                    check.obligation,
                    Obligation::InitialCoverage | Obligation::SuccessorCoverage(_)
                )
            {
                for value in &check.witness {
                    println!(
                        "  {:?} {} = {}'b{}",
                        value.frame,
                        value.name,
                        value.bits.len(),
                        value.bits
                    );
                }
                println!("  Local coverage witness; reachability is not established.");
            }
            if !check.answer.status.is_definite() {
                for attempt in &check.answer.attempts {
                    eprintln!(
                        "  {}: {:?} {}",
                        attempt.backend.name(),
                        attempt.status,
                        attempt.diagnostic
                    );
                }
            }
        }
        println!(
            "Abstraction over-approximation: {:?}; conditional on the RTL environment and initial boundary; liveness not checked",
            report.verdict
        );
        return Ok(if report.verdict == Verdict::Proven {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(2)
        });
    }
    Ok(ExitCode::SUCCESS)
}

fn print_initialization(report: &vigil::verification::Report) {
    eprintln!("Undriven nets: {:?}", report.net_semantics);
    eprintln!("External input domain: {:?}", report.input_domain);
    eprintln!("Clock schedule: {:?}", report.clocking);
    if let Some(initialization) = &report.initialization {
        eprintln!("Initial-state source: {:?}", initialization.source);
        eprintln!(
            "Unspecified storage: {:?}; source initial processes: {}; initialization steps: {}",
            initialization.uninitialized,
            initialization.initial_processes,
            initialization.protocol_steps
        );
        if let Some(premise) = &initialization.premise {
            eprintln!("Initialization premise: {premise}");
        }
        for warning in &initialization.warnings {
            eprintln!("Warning: {warning}");
        }
    }
}

fn run_case(cli: &Cli) -> Result<ExitCode, String> {
    let mut case = vigil::case::Case::read(cli.case.as_ref().unwrap())?;
    if let Some(mode) = cli.reset_mode {
        case.reset_mode = mode;
    }
    use vigil::case::Targets;
    let lemmas_source = match &cli.lemmas {
        Some(path) => Some((
            vigil::workspace::read_candidate(path)?,
            path.display().to_string(),
        )),
        None => None,
    };
    let narrowed;
    let selection = if let Some(target) = &cli.lemma_target {
        narrowed = Targets::Named(vec![target.clone()]);
        &narrowed
    } else if let Some(target) = &cli.logic_target {
        narrowed = Targets::Named(vec![target.clone()]);
        &narrowed
    } else {
        &case.targets
    };
    let mut lowered_names: Vec<String> = match selection {
        Targets::All(_) => Vec::new(),
        Targets::Named(names) => names.clone(),
    };
    if !lowered_names.is_empty() {
        for premise in &cli.assume_lemmas {
            if !lowered_names.contains(premise) {
                lowered_names.push(premise.clone());
            }
        }
    }
    let mut lowering = vigil::frontend::Lowering::for_targets(&lowered_names);
    if let Some((src, path)) = lemmas_source.as_ref() {
        lowering = lowering.with_lemmas(src, path);
    }
    let design = lowering.design(&case.request).map_err(|e| e.to_string())?;
    for reset in &case.resets {
        reset.resolve(&design.design).map_err(|e| e.to_string())?;
    }
    if let Some(target) = &cli.logic_target
        && let Targets::Named(names) = &case.targets
        && !names.contains(target)
    {
        let selected = vigil::case::resolve_assert_target(&design.design, target)?;
        if !names
            .iter()
            .any(|n| vigil::case::resolve_assert_target(&design.design, n) == Ok(selected))
        {
            return Err("logical target is not selected by the fixed case configuration".into());
        }
    }
    let targets = if let Some(lemma) = &cli.lemma_target {
        vec![lemma.clone()]
    } else {
        selection.select(&design.design)?
    };
    if let Some(path) = &cli.check_composition {
        if targets.len() != 1 {
            return Err(
                "--check-composition requires one configured goal; use --logic-target".into(),
            );
        }
        let report = vigil::verification::composition::replay(
            &case,
            &targets[0],
            path,
            &cli.temporal_checker(),
            &cli.rtl_solver()?,
        )?;
        println!("{report:#}");
        return Ok(if report["property_proved"] == true {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(2)
        });
    }
    if cli.describe_logic || cli.check_reduction.is_some() || cli.propose_reduction || cli.prove {
        return run_logic(cli, &case, &design, targets, lowered_names, lemmas_source);
    }
    if cli.logic_target.is_some()
        || cli.lemma_target.is_some()
        || cli.lemmas.is_some()
        || !cli.assume_lemmas.is_empty()
    {
        return Err("--logic-target/--lemma-target/--lemmas/--assume-lemma require a logical reduction operation".into());
    }
    if let Some(path) = &cli.certificate {
        if targets.len() != 1 {
            return Err("--certificate requires exactly one selected target".into());
        }
        let task = case.task(targets[0].clone())?;
        let mut config =
            vigil::solver::Config::new(std::env::current_exe().map_err(|e| e.to_string())?);
        config.timeout = std::time::Duration::from_millis(cli.solver_timeout_ms);
        let solver = vigil::solver::Portfolio::new(config).map_err(|e| e.to_string())?;
        let report = task.check_coverage(&vigil::workspace::read_candidate(path)?, &solver)?;
        println!(
            "{}",
            serde_json::to_string_pretty(&vigil::reporting::coverage(&report))
                .map_err(|e| e.to_string())?
        );
        return Ok(if report.verdict == vigil::verification::Verdict::Proven {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(2)
        });
    }
    if cli.verify_abstraction {
        return Err("--case --verify-abstraction requires --certificate".into());
    }
    std::fs::create_dir_all(&cli.output_dir).map_err(|e| e.to_string())?;
    for target in targets {
        let task = case.task(target.clone())?;
        vigil::workspace::write_context(&task, &cli.output_dir.join(&target))?;
    }
    println!("Prepared fixed verification context; no property proof was performed.");
    Ok(ExitCode::SUCCESS)
}

fn run_logic(
    cli: &Cli,
    case: &vigil::case::Case,
    design: &vigil::frontend::LoweredDesign,
    targets: Vec<String>,
    lowered_names: Vec<String>,
    lemmas_source: Option<(String, String)>,
) -> Result<ExitCode, String> {
    use vigil::logic::{reduction, source::SourceContract};
    if cli.check_reduction.is_some() && targets.len() != 1 {
        return Err("--check-reduction requires one target; use --logic-target".into());
    }
    let is_conditional = !cli.assume_lemmas.is_empty();
    let is_lemma_check = cli.lemma_target.is_some();
    for name in targets {
        let id = vigil::case::resolve_assert_target(&design.design, &name)?;
        let premise_ids = cli
            .assume_lemmas
            .iter()
            .map(|name| vigil::case::resolve_assert_target(&design.design, name))
            .collect::<Result<Vec<_>, _>>()?;
        let source = SourceContract::read_with_premises(&design.design, id, &premise_ids)?;
        let mut report = source.describe(&design.design, &design.source_files);
        if !case.clocks.is_empty() {
            let mut bindings = Vec::new();
            for spec in &case.clocks {
                bindings.push(serde_json::json!({"vig_observe":"clock_phase", "vig_of":spec.name(), "width":2}));
                if let vigil::symbolic::transition::ClockSpec::Config(c) = spec
                    && let Some(iv) = &c.interval
                {
                    bindings.push(serde_json::json!({"vig_observe":"clock_gap", "vig_of":spec.name(), "width":iv.gap_width(), "max_edges":iv.max_edges}));
                }
            }
            report["clock_observations"] = bindings.into();
        }
        if is_lemma_check {
            report["component"] = "temporal_lemma_check".into();
        } else if cli.prove || cli.check_proof.is_some() {
            report["component"] = "rtl_liveness".into();
            report["semantics"] =
                "fixed RTL, startup, environment and infinite target-clock sampling".into();
        }
        if is_conditional {
            report["conditional"] = true.into();
            report["unverified_assumed_lemmas"] = serde_json::json!(cli.assume_lemmas);
        }
        if cli.check_reduction.is_some() || cli.propose_reduction || cli.prove {
            let rtl_solver = || cli.rtl_solver();
            let checker = cli.temporal_checker();
            if let Some(path) = &cli.check_reduction {
                let proposal: reduction::Proposal =
                    serde_json::from_str(&vigil::workspace::read_candidate(path)?)
                        .map_err(|e| format!("invalid reduction certificate: {e}"))?;
                let checked = reduction::check(&source.contract, &proposal, &checker)?;
                report["check"] = checked.describe();
                if let Some(graph) = &cli.check_proof {
                    let task = if lemmas_source.is_some() || is_conditional || is_lemma_check {
                        let sel = if lowered_names.is_empty() {
                            vec![name.clone()]
                        } else {
                            lowered_names.clone()
                        };
                        vigil::verification::task::Task::from_configuration_with_lemmas(
                            case.request.clone(),
                            sel,
                            lemmas_source.clone(),
                            name.clone(),
                            case.clocks.clone(),
                            case.transition_options(),
                            &case.initialization,
                        )?
                    } else {
                        case.task(name.clone())?
                    };
                    let result = task.check_liveness_with_premises(
                        &vigil::workspace::read_candidate(graph)?,
                        &checked,
                        &cli.assume_lemmas,
                        &rtl_solver()?,
                    )?;
                    let leaf_ok = result.property_proved && !result.property_refuted;
                    if is_conditional || is_lemma_check {
                        report["property_proved"] = false.into();
                        report["property_refuted"] = false.into();
                        if is_conditional {
                            report["conditional_proved"] = leaf_ok.into();
                        }
                        if is_lemma_check {
                            report["lemma_proved"] = leaf_ok.into();
                        }
                    } else {
                        report["property_proved"] = result.property_proved.into();
                        report["property_refuted"] = result.property_refuted.into();
                    }
                    report["rtl"] = serde_json::json!(result);
                    if !leaf_ok {
                        println!("{report:#}");
                        return Ok(ExitCode::from(if result.property_refuted { 3 } else { 2 }));
                    }
                }
            } else {
                std::fs::create_dir_all(&cli.output_dir).map_err(|e| e.to_string())?;
                // Keep each run, including rejected candidates and solver feedback.
                let root = tempfile::Builder::new()
                    .prefix("logic-")
                    .tempdir_in(&cli.output_dir)
                    .map_err(|e| e.to_string())?
                    .keep();
                let config = vigil::llm::Config::from_env().map_err(|e| e.to_string())?;
                let agent_context = source.describe_for_agent(&design.design);
                let run = vigil::logic::agent::run(
                    &source.contract,
                    &agent_context,
                    &config,
                    &checker,
                    &root.join("run"),
                    cli.reduction_checks as usize,
                )?;
                let mut accepted = run.accepted;
                report["run"] = serde_json::to_value(&run).map_err(|e| e.to_string())?;
                if cli.prove && accepted {
                    let path = run
                        .certificate
                        .as_ref()
                        .ok_or("missing accepted reduction")?;
                    let proposal = serde_json::from_str(&vigil::workspace::read_candidate(path)?)
                        .map_err(|e| e.to_string())?;
                    let checked = reduction::check(&source.contract, &proposal, &checker)?;
                    report["check"] = checked.describe();
                    std::fs::write(
                        root.join("source-bindings.json"),
                        serde_json::to_vec(&source.describe_bindings(
                            &design.design,
                            &design.source_files,
                            &report["clock_observations"],
                        ))
                        .map_err(|e| e.to_string())?,
                    )
                    .map_err(|e| e.to_string())?;
                    let graph_config = if run.fallback_from.is_some()
                        && let Some(model) = run.model.as_ref()
                    {
                        config
                            .clone()
                            .with_model(model.clone())
                            .map_err(|e| e.to_string())?
                    } else {
                        config.clone()
                    };
                    let graph = vigil::logic::agent::graph(
                        vigil::logic::agent::GraphContext {
                            case,
                            goal: &name,
                            checker: &checker,
                            clock_observations: &report["clock_observations"],
                        },
                        &checked,
                        &graph_config,
                        &rtl_solver()?,
                        &root,
                        cli.reduction_checks as usize,
                    )?;
                    accepted = graph.accepted;
                    let bundle = root.join("composition/bundle.json");
                    if accepted && bundle.is_file() {
                        report["composition_bundle"] = serde_json::json!(bundle);
                    } else if let Some(path) = graph.certificate.as_ref() {
                        std::fs::copy(path, root.join("proof.sva")).map_err(|e| e.to_string())?;
                    }
                    let refuted =
                        accepted && graph.final_check.feedback["property_refuted"] == true;
                    report["property_proved"] =
                        (accepted && graph.final_check.feedback["property_proved"] == true).into();
                    report["property_refuted"] = refuted.into();
                    report["graph_run"] = serde_json::json!(graph);
                    if refuted {
                        println!("{report:#}");
                        return Ok(ExitCode::from(3));
                    }
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
                );
                if !accepted {
                    return Ok(ExitCode::from(2));
                }
                continue;
            }
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    }
    Ok(ExitCode::SUCCESS)
}

impl Cli {
    fn temporal_checker(&self) -> vigil::logic::spot::TemporalBackend {
        use std::os::unix::fs::PermissionsExt;
        use vigil::logic::{
            nuxmv::NuXmv,
            spot::{Spot, TemporalBackend},
        };
        let timeout = std::time::Duration::from_millis(self.solver_timeout_ms);
        let nu = |executable| {
            TemporalBackend::NuXmv(NuXmv {
                executable,
                timeout,
            })
        };
        let spot = |executable| {
            TemporalBackend::Spot(Spot {
                executable,
                timeout,
            })
        };
        self.nuxmv
            .clone()
            .map(nu)
            .or_else(|| self.spot.clone().map(spot))
            .or_else(|| std::env::var_os("VIGIL_NUXMV_BIN").map(|p| nu(p.into())))
            .or_else(|| std::env::var_os("VIGIL_SPOT_BIN").map(|p| spot(p.into())))
            .or_else(|| {
                std::env::split_paths(&std::env::var_os("PATH")?)
                    .map(|p| p.join("nuXmv"))
                    .find(|p| {
                        p.metadata()
                            .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
                    })
                    .map(nu)
            })
            .unwrap_or_else(|| spot("ltlfilt".into()))
    }

    fn rtl_solver(&self) -> Result<vigil::solver::Portfolio, String> {
        let mut config =
            vigil::solver::Config::new(std::env::current_exe().map_err(|e| e.to_string())?);
        config.timeout = std::time::Duration::from_millis(self.solver_timeout_ms);
        let solver = vigil::solver::Portfolio::new(config).map_err(|e| e.to_string())?;
        Ok(match &self.smt_dir {
            Some(dir) => solver.inspecting(dir.clone()),
            None => solver,
        })
    }
}

fn compact_candidate_reply(mailbox: &Path, report: &serde_json::Value) -> serde_json::Value {
    if report["accepted"] == true {
        let mut receipt = serde_json::json!({
            "request_id": report["request_id"],
            "accepted": true,
            "budget_charged": report["budget_charged"],
            "remaining_checks": report["remaining_checks"],
            "remaining_frontend_retries": report["remaining_frontend_retries"],
        });
        if let Some(id) = report["request_id"].as_str() {
            receipt["full_response"] = mailbox
                .join(format!("response-{id}.json"))
                .display()
                .to_string()
                .into();
        }
        return receipt;
    }
    let feedback = &report["feedback"];
    let Some(obligations) = feedback["obligations"].as_array() else {
        return report.clone();
    };
    let Some(pointer) = feedback["next_check"]["evidence"].as_str() else {
        return report.clone();
    };
    if obligations.is_empty() || (obligations.len() == 1 && !pointer.starts_with("/obligations/0/"))
    {
        return report.clone();
    }
    let Some(focal) = feedback.pointer(pointer) else {
        return report.clone();
    };
    let mut compact_feedback = serde_json::json!({
        "coverage": feedback["coverage"],
        "property_proved": feedback["property_proved"],
        "property_refuted": feedback["property_refuted"],
        "obligations_total": obligations.len(),
        "next_check": feedback["next_check"],
        "focal_evidence": focal,
    });
    for key in ["failed_leaf", "failed_goal", "cached_lemmas"] {
        if let Some(value) = feedback.get(key) {
            compact_feedback[key] = value.clone();
        }
    }
    // Include initial reached_state alongside checkpoint bad_entry_state when split across checks.
    if focal.get("bad_entry_state").is_some()
        && let Some(prefix) = pointer.split("/checks/").next()
        && let Some(reached) = feedback
            .pointer(&format!("{prefix}/checks/0/reached_state"))
            .filter(|v| !v.is_null())
    {
        compact_feedback["reached_state"] = reached.clone();
    }
    if let Some(id) = report["request_id"].as_str() {
        compact_feedback["full_response"] = mailbox
            .join(format!("response-{id}.json"))
            .display()
            .to_string()
            .into();
    }
    let mut out = report.clone();
    out["feedback"] = compact_feedback;
    out
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().collect();
    if args.get(1).is_some_and(|a| a == "--check-candidate") {
        if args.len() != 4 {
            eprintln!("usage: vigil --check-candidate MAILBOX CANDIDATE.txt");
            return ExitCode::FAILURE;
        }
        return match vigil::llm::session::check_workspace(Path::new(&args[2]), Path::new(&args[3]))
        {
            Ok(report) => {
                let display = compact_candidate_reply(Path::new(&args[2]), &report);
                println!("{}", serde_json::to_string(&display).unwrap());
                if report["accepted"] == true {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(2)
                }
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        };
    }
    let pooled = args.get(1).is_some_and(|a| a == "--solver-worker-pool");
    if pooled || args.get(1).is_some_and(|a| a == "--solver-worker") {
        return match args
            .get(2)
            .and_then(|s| s.to_str())
            .map(vigil::solver::Backend::from_name)
        {
            Some(Ok(backend)) if args.len() == 3 && pooled => {
                vigil::solver::worker_pool_main(backend)
            }
            Some(Ok(backend)) if args.len() == 3 => vigil::solver::worker_main(backend),
            _ => ExitCode::FAILURE,
        };
    }
    match run(Cli::parse()) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn single_obligation_compacts_only_when_the_focus_is_nested() {
        let mut report = json!({"request_id":"a1", "accepted":false, "feedback":{
            "obligations":[{"checks":[{"reached_state":{"q":1}}, {"status":"Unsat"}, {"bad_entry_state":{"q":0}}]}],
            "next_check":{"evidence":"/obligations/0"}
        }});
        let mailbox = Path::new(".checks");
        assert_eq!(compact_candidate_reply(mailbox, &report), report);
        report["feedback"]["next_check"]["evidence"] = json!("/obligations/0/checks/2");
        let display = compact_candidate_reply(mailbox, &report);
        let feedback = &display["feedback"];
        assert_eq!(
            feedback["focal_evidence"],
            json!({"bad_entry_state":{"q":0}})
        );
        assert_eq!(feedback["reached_state"], json!({"q":1}));
        assert_eq!(feedback["full_response"], ".checks/response-a1.json");
        assert!(feedback.get("obligations").is_none());
    }

    #[test]
    fn composition_focus_preserves_cut_identity_and_descriptions_are_lossless() {
        let mailbox = Path::new(".checks");
        let mut report = json!({"accepted":false,"feedback":{"describe_only":true,"describe":{"bindings":{"atoms":["large context".repeat(500)]}}}});
        assert_eq!(compact_candidate_reply(mailbox, &report), report);
        report["feedback"] = json!({"failed_leaf":"Stage1","cached_lemmas":[{"target":"Ready","cached":true}],"obligations":[{}, {"rank":"R"}],"next_check":{"evidence":"/obligations/1"}});
        let display = compact_candidate_reply(mailbox, &report);
        for key in ["failed_leaf", "cached_lemmas", "next_check"] {
            assert_eq!(display["feedback"][key], report["feedback"][key]);
        }
        assert_eq!(display["feedback"]["focal_evidence"]["rank"], "R");
    }

    #[test]
    fn accepted_reply_is_a_receipt_with_or_without_obligations() {
        let receipt = json!({"accepted":true, "request_id":"a1", "budget_charged":true,
            "remaining_checks":1, "remaining_frontend_retries":2,
            "full_response":".checks/response-a1.json"});
        for feedback in [json!({"histories":["h"]}), json!({"obligations":[{}, {}]})] {
            let mut report = receipt.clone();
            report.as_object_mut().unwrap().remove("full_response");
            report["feedback"] = feedback;
            assert_eq!(
                compact_candidate_reply(Path::new(".checks"), &report),
                receipt
            );
        }
    }
}
