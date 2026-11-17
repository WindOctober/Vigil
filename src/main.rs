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

    /// Benchmark case configuration; certificates are generated as run artifacts.
    #[arg(long, conflicts_with_all = ["includes", "defines", "tops", "parameters", "verify_liveness", "verify_abstraction", "show_transitions", "check_transition"])]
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
        required_if_eq_any = [("verify_liveness", "true"), ("verify_abstraction", "true"),
            ("check_transition", "true"), ("show_transitions", "true")])]
    clocks: Vec<vigil::symbolic::transition::ClockSpec>,

    /// Prove initial and successor coverage of the abstraction graph (not liveness).
    #[arg(long)]
    verify_abstraction: bool,

    /// Check conditional sampled recurrence using a progress certificate.
    #[arg(long, conflicts_with = "verify_abstraction")]
    verify_liveness: bool,

    /// Check one certificate against a fixed configured target.
    #[arg(long, requires = "case")]
    certificate: Option<PathBuf>,

    /// Maximum number of agent-requested diagnostic checks.
    #[arg(long, default_value_t = 32, value_parser = clap::value_parser!(u32).range(1..))]
    max_checks: u32,

    /// Wall-clock limit for a portfolio query, including formula construction in workers.
    #[arg(long, default_value_t = 30_000, value_parser = clap::value_parser!(u64).range(1..))]
    solver_timeout_ms: u64,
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
    let make_solver = || {
        let mut config =
            vigil::solver::Config::new(std::env::current_exe().map_err(|e| e.to_string())?);
        config.timeout = std::time::Duration::from_millis(cli.solver_timeout_ms);
        vigil::solver::Portfolio::new(config).map_err(|e| e.to_string())
    };
    for diagnostic in &result.design.diagnostics {
        eprintln!("{diagnostic}");
    }
    if cli.check_transition || cli.show_transitions {
        let expressions = result.graph.state_expressions();
        let mut system = vigil::symbolic::transition::TransitionSystem::with_options(
            &result.design.design,
            &expressions,
            options,
        )
        .map_err(|error| format!("transition construction failed: {error}"))?;
        system
            .schedule_clocks(&result.design.design, &cli.clocks)
            .map_err(|e| e.to_string())?;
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
            "Target: {}; {} persistent assumptions, {} sampled assumptions, {} checked configuration requirements; source clock-progress premise: {}",
            result.design.design.property(target).name,
            contract.assumptions.len(),
            contract.sampled.len(),
            contract.requirements.len(),
            contract.clock_progress.is_some()
        );
    }
    if cli.verify_liveness {
        let report = vigil::liveness::verify(
            &result.design.design,
            &result.graph,
            vigil::initialization::InitialState::Auto,
            &cli.clocks,
            options,
            &make_solver()?,
        )
        .map_err(|e| e.to_string())?;
        print_initialization(&report.coverage);
        println!(
            "{}",
            serde_json::to_string_pretty(&vigil::reporting::feedback(&report))
                .map_err(|e| e.to_string())?
        );
        return Ok(if report.verdict == vigil::liveness::Verdict::Proven {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(2)
        });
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
    use vigil::llm::{Config, session};
    use vigil::verification::outcome::Verdict;
    use vigil::workspace::read_candidate;
    let case = vigil::case::Case::read(cli.case.as_ref().unwrap())?;
    let design = vigil::frontend::lower(&case.request).map_err(|e| e.to_string())?;
    let targets = case.targets.select(&design.design)?;
    if cli.certificate.is_some() && targets.len() != 1 {
        return Err("--certificate requires exactly one selected target".into());
    }
    let executable = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut config = vigil::solver::Config::new(executable.clone());
    config.timeout = std::time::Duration::from_millis(cli.solver_timeout_ms);
    let solver = vigil::solver::Portfolio::new(config).map_err(|e| e.to_string())?;
    if let Some(path) = &cli.certificate {
        let task = case.task(targets[0].clone())?;
        task.ensure_supported()?;
        let result = task.check(&read_candidate(path)?, &solver);
        println!(
            "{}",
            serde_json::to_string_pretty(&result).map_err(|e| e.to_string())?
        );
        return Ok(if result.verdict() == Verdict::Proven {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(2)
        });
    }
    std::fs::create_dir_all(&cli.output_dir).map_err(|e| e.to_string())?;
    let run_dir = tempfile::Builder::new()
        .prefix("run-")
        .tempdir_in(&cli.output_dir)
        .map_err(|e| e.to_string())?
        .keep();
    eprintln!("Run artifacts: {}", run_dir.display());
    let agent_config = Config::from_env().map_err(|e| e.to_string())?;
    let mut targets_report = Vec::new();
    let mut all_proven = true;
    for (index, target) in targets.iter().enumerate() {
        let outcome = case.task(target.clone()).and_then(|task| {
            session::run(
                &task,
                &agent_config,
                &solver,
                &executable,
                &run_dir.join(format!("assertion-{index}")),
                cli.max_checks as usize,
            )
        });
        let result = match outcome {
            Ok(report) => {
                all_proven &= report.verdict == Verdict::Proven;
                serde_json::to_value(report).map_err(|e| e.to_string())?
            }
            Err(error) => {
                all_proven = false;
                serde_json::json!({"verdict":"NotProven", "error":error})
            }
        };
        targets_report.push(serde_json::json!({"target":target, "result":result}));
    }
    let report =
        serde_json::json!({"case":case.id, "all_proven":all_proven, "targets":targets_report});
    let text = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    std::fs::write(run_dir.join("report.json"), &text).map_err(|e| e.to_string())?;
    println!("{text}");
    Ok(if all_proven {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(2)
    })
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().collect();
    if args.get(1).is_some_and(|a| a == "--check-candidate") {
        if args.len() != 4 {
            eprintln!("usage: vigil --check-candidate MAILBOX CANDIDATE.sva");
            return ExitCode::FAILURE;
        }
        return match vigil::llm::session::check_workspace(Path::new(&args[2]), Path::new(&args[3]))
        {
            Ok(report) => {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
                if report["verdict"] == "Proven" {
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
    if args.get(1).is_some_and(|a| a == "--solver-worker") {
        return match args
            .get(2)
            .and_then(|s| s.to_str())
            .map(vigil::solver::Backend::from_name)
        {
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
