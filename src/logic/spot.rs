//! Infinite-word satisfiability using Spot's exact language-emptiness filter.
use super::{
    ltl::{Binary, Ltl},
    nuxmv::NuXmv,
    reduction::{History, history_extension},
};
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
        // Count languages not contained in empty. Do not use --satisfiable:
        // on Spot 2.16.3 it reports !{1[*];p} satisfiable even though the
        // PSL language is empty (a weak closure can wait for p forever).
        let mut child = Command::new(&self.executable)
            .args(["--imply=0", "--invert-match", "--count", "-F", "-"])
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

/// Results describe the counterexample language: Unsat means valid.
pub trait TemporalChecker {
    fn check_sat(&self, formula: &Ltl) -> Result<Status, String>;
    fn check_implication(
        &self,
        histories: &[History],
        premise: &Ltl,
        goal: &Ltl,
    ) -> Result<Status, String> {
        let diff = Ltl::binary(Binary::And, premise.clone(), goal.clone().negated());
        self.check_sat(&Ltl::binary(
            Binary::And,
            history_extension(histories, &diff)?,
            diff,
        ))
    }
}

impl TemporalChecker for Spot {
    fn check_sat(&self, formula: &Ltl) -> Result<Status, String> {
        self.check(formula)
    }
}

pub enum TemporalBackend {
    Spot(Spot),
    NuXmv(NuXmv),
}

impl TemporalBackend {
    fn checker(&self) -> &dyn TemporalChecker {
        match self {
            Self::Spot(s) => s,
            Self::NuXmv(n) => n,
        }
    }
}
impl TemporalChecker for TemporalBackend {
    fn check_sat(&self, formula: &Ltl) -> Result<Status, String> {
        self.checker().check_sat(formula)
    }
    fn check_implication(
        &self,
        histories: &[History],
        premise: &Ltl,
        goal: &Ltl,
    ) -> Result<Status, String> {
        self.checker().check_implication(histories, premise, goal)
    }
}
