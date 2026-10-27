use clap::Parser;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vigil::ffi::CompileRequest;
use vigil::frontend::lower_with_model;

#[derive(Debug, Parser)]
#[command(
    version,
    about = "Lower SystemVerilog through Slang into VIR and validate abstraction-model inputs"
)]
struct Cli {
    /// SystemVerilog source file.
    #[arg(value_name = "SOURCE.sv")]
    source: PathBuf,

    /// Abstraction graph encoded as annotated SVA property declarations.
    #[arg(value_name = "MODEL.sva")]
    model: PathBuf,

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
    let source = input_path(&cli.source, "sv")?;
    let model = input_path(&cli.model, "sva")?;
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
    let result = lower_with_model(
        &CompileRequest {
            source_files: vec![source.to_string_lossy().into_owned()],
            include_dirs,
            defines: cli.defines,
            top_modules: cli.tops,
            parameters: cli.parameters,
        },
        &model_text,
        &model.to_string_lossy(),
    )
    .map_err(|error| format!("Slang-to-VIR conversion failed: {error}"))?;
    for diagnostic in &result.design.diagnostics {
        eprintln!("{diagnostic}");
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
            "Target: {}; {} persistent assumptions, {} initial assumptions, {} checked configuration requirements; clock progress: {}",
            result.design.design.property(target).name,
            contract.assumptions.len(),
            contract.initial_assumptions.len(),
            contract.requirements.len(),
            contract.clock_progress.is_some()
        );
    }
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().collect();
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
