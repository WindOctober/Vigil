//! Infinite-word satisfiability using Spot's exact language-emptiness filter.
use super::ltl::Ltl;
use crate::solver::Status;
use std::io::{Read, Seek, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub struct Spot {
    /// Installed `ltlfilt`, not a shell command.
    pub executable: PathBuf,
    pub timeout: Duration,
}

impl Spot {
    pub fn check(&self, formula: &Ltl) -> Result<Status, String> {
        if !formula.is_future() {
            return Err("Spot requires future-only LTL".into());
        }
        if self.timeout.is_zero() {
            return Err("Spot requires a positive timeout".into());
        }
        let replacements = formula
            .atoms()
            .into_iter()
            .enumerate()
            .map(|(i, name)| (name, Ltl::Atom(format!("p{i}"))))
            .collect();
        // Identifiers have already been renamed, so only constant tokens are
        // changed here. No raw certificate text reaches the external parser.
        let text = formula
            .substitute(&replacements)
            .to_string()
            .replace("True", "1")
            .replace("False", "0");
        let mut input = tempfile::tempfile().map_err(|e| e.to_string())?;
        writeln!(input, "{text}").map_err(|e| e.to_string())?;
        input.rewind().map_err(|e| e.to_string())?;
        let mut output = tempfile::tempfile().map_err(|e| e.to_string())?;
        let mut errors = tempfile::tempfile().map_err(|e| e.to_string())?;
        // Exactly one formula. The filter counts satisfiable formulas; it does
        // not merely simplify syntax or use a bounded search. No LTLf conversion.
        let mut child = Command::new(&self.executable)
            .args(["--satisfiable", "--count", "-F", "-"])
            .stdin(Stdio::from(input))
            .stdout(Stdio::from(output.try_clone().map_err(|e| e.to_string())?))
            .stderr(Stdio::from(errors.try_clone().map_err(|e| e.to_string())?))
            .spawn()
            .map_err(|e| format!("cannot start Spot: {e}"))?;
        let start = Instant::now();
        let exit = loop {
            match child.try_wait() {
                Ok(Some(exit)) => break exit,
                Ok(None) if start.elapsed() < self.timeout => {
                    std::thread::sleep(Duration::from_millis(10))
                }
                Ok(None) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Ok(Status::Timeout);
                }
                Err(error) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(format!("cannot wait for Spot: {error}"));
                }
            }
        };
        output.rewind().map_err(|e| e.to_string())?;
        errors.rewind().map_err(|e| e.to_string())?;
        let mut count = String::new();
        let mut diagnostic = String::new();
        output
            .read_to_string(&mut count)
            .map_err(|e| e.to_string())?;
        errors
            .read_to_string(&mut diagnostic)
            .map_err(|e| e.to_string())?;
        // Exit 1 is normal for an empty filter result, not a solver failure.
        // Parse errors, signals, and unexpected output are never UNSAT.
        match (exit.code(), count.trim()) {
            (Some(0), "1") => Ok(Status::Sat),
            (Some(1), "0") => Ok(Status::Unsat),
            _ => Err(format!("Spot failed ({exit}): {count}\n{diagnostic}")),
        }
    }
}
