use clap::Parser;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vigil::ffi::{CompileRequest, compile};

#[derive(Debug, Parser)]
#[command(
    version,
    about = "Compile SystemVerilog through Slang and validate abstraction-model inputs"
)]
struct Cli {
    /// SystemVerilog source file.
    #[arg(value_name = "SOURCE.sv")]
    source: PathBuf,

    /// Abstraction-model file; only its path is checked, not its contents.
    #[arg(value_name = "MODEL.vig")]
    model: PathBuf,

    /// Include search directory; may be repeated.
    #[arg(short = 'I', long = "include", value_name = "DIR")]
    includes: Vec<PathBuf>,

    /// Preprocessor definition in NAME or NAME=VALUE form; may be repeated.
    #[arg(short = 'D', long = "define", value_name = "MACRO")]
    defines: Vec<String>,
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
    input_path(&cli.model, "vig")?;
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
    let result = compile(&CompileRequest {
        source_files: vec![source.to_string_lossy().into_owned()],
        include_dirs,
        defines: cli.defines,
        top_modules: Vec::new(),
    })
    .map_err(|error| format!("Slang FFI failed: {error}"))?;
    for diagnostic in &result.diagnostics {
        eprintln!("{diagnostic}");
    }
    if result.ok {
        Ok(ExitCode::SUCCESS)
    } else {
        Ok(ExitCode::FAILURE)
    }
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}
