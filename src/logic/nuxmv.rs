//! Infinite-word checks on a total symbolic machine. Only generated identifiers
//! reach nuXmv; a history reads the current sample, never the next inputs.
use super::{
    ltl::{Binary as B, Ltl, Unary as U},
    reduction::{History, dependencies},
    spot::TemporalChecker,
};
use crate::solver::Status;
use std::{
    collections::BTreeMap,
    fmt::Write,
    fs,
    io::{self, BufRead, BufReader},
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
mod sequences;

pub struct NuXmv {
    pub executable: PathBuf,
    pub timeout: Duration,
}

#[derive(Default)]
struct Model {
    body: String,
    names: BTreeMap<String, String>,
    serial: usize,
    deadline: Option<Instant>,
}

pub(super) enum BuildError {
    Timeout,
    Message(String),
}

impl From<String> for BuildError {
    fn from(message: String) -> Self {
        Self::Message(message)
    }
}

impl Model {
    fn new(
        histories: &[History],
        premise: Option<&Ltl>,
        goal: &Ltl,
        deadline: Option<Instant>,
    ) -> Result<Self, BuildError> {
        if !goal.is_future() || premise.is_some_and(|p| !p.is_future()) {
            return Err("nuXmv requires future-only LTL".to_string().into());
        }
        let mut declared = std::collections::HashSet::with_capacity(histories.len());
        for h in histories {
            if !declared.insert(h.name.as_str()) {
                return Err(format!("duplicate history name: {}", h.name).into());
            }
        }
        let mut m = Self {
            body: "MODULE main\n".into(),
            deadline,
            ..Self::default()
        };
        let mut live = dependencies(histories, goal);
        if let Some(p) = premise {
            live.extend(dependencies(histories, p));
        }
        let hs: Vec<_> = histories
            .iter()
            .filter(|h| live.contains(&h.name))
            .collect();
        for (i, h) in hs.iter().enumerate() {
            if !h.update.is_state() || !live.remove(&h.name) {
                return Err(format!("invalid live history: {}", h.name).into());
            }
            m.names.insert(h.name.clone(), format!("h{i}"));
        }
        for (i, name) in live.into_iter().enumerate() {
            let p = format!("p{i}");
            writeln!(m.body, "VAR {p} : boolean;").unwrap();
            m.names.insert(name, p);
        }
        // A variable-free model has an empty state space in nuXmv's BDD engine.
        if m.names.is_empty() {
            m.body.push_str("VAR dummy : boolean;\n");
        }
        for h in hs {
            let update = m.expr(&h.update)?;
            m.cell(
                &m.names[&h.name].clone(),
                "boolean",
                boolean(h.initial),
                &update,
            );
        }
        Ok(m)
    }

    fn cell(&mut self, name: &str, ty: &str, init: &str, next: &str) {
        writeln!(
            self.body,
            "VAR {name} : {ty};\nASSIGN init({name}) := {init};\n       next({name}) := {next};"
        )
        .unwrap();
    }
    fn fresh(&mut self) -> String {
        self.serial += 1;
        format!("m{}", self.serial)
    }
    fn delay(&mut self, input: &str) -> String {
        let name = self.fresh();
        self.cell(&name, "boolean", "FALSE", input);
        name
    }
    fn expr(&mut self, f: &Ltl) -> Result<String, BuildError> {
        self.render(f, false)
    }
    fn render(&mut self, f: &Ltl, at_origin: bool) -> Result<String, BuildError> {
        Ok(match f {
            Ltl::Constant(v) => boolean(*v).into(),
            Ltl::Atom(a) => self.names[a].clone(),
            Ltl::Unary(op, x) => {
                if at_origin
                    && *op == U::Always
                    && let Some(s) = self.monitor(x)?
                {
                    return Ok(s);
                }
                let origin = at_origin && *op == U::Not;
                let op = match op {
                    U::Not => "!",
                    U::Next => "X",
                    U::Always => "G",
                    U::Eventually => "F",
                    _ => return Err("unexpected past operator".to_string().into()),
                };
                format!("({op} {})", self.render(x, origin)?)
            }
            Ltl::Binary(op, a, b) => {
                let origin = at_origin && matches!(op, B::And | B::Or);
                let op = match op {
                    B::And => "&",
                    B::Or => "|",
                    B::Until => "U",
                    B::Release => "V",
                    B::Since => return Err("unexpected past operator".to_string().into()),
                };
                format!(
                    "({} {op} {})",
                    self.render(a, origin)?,
                    self.render(b, origin)?
                )
            }
            Ltl::Sequence(s) => self.sequence_to_ltl(s)?,
        })
    }
}
fn boolean(v: bool) -> &'static str {
    if v { "TRUE" } else { "FALSE" }
}

impl TemporalChecker for NuXmv {
    fn check_sat(&self, f: &Ltl) -> Result<Status, String> {
        self.solve(&[], None, f)
    }
    fn check_implication(&self, hs: &[History], p: &Ltl, g: &Ltl) -> Result<Status, String> {
        self.solve(hs, Some(p), g)
    }
}

impl NuXmv {
    fn solve(&self, hs: &[History], premise: Option<&Ltl>, goal: &Ltl) -> Result<Status, String> {
        let deadline = Instant::now() + self.timeout;
        let built = (|| -> Result<String, BuildError> {
            let mut m = Model::new(hs, premise, goal, Some(deadline))?;
            let goal = m.render(goal, true)?;
            let spec = match premise {
                Some(p) => format!("({} -> {goal})", m.render(p, true)?),
                None => format!("(! {goal})"),
            };
            writeln!(m.body, "LTLSPEC {spec}").unwrap();
            Ok(m.body)
        })();
        let model = match built {
            Ok(model) => model,
            Err(BuildError::Timeout) => return Ok(Status::Timeout),
            Err(BuildError::Message(e)) => return Err(e),
        };
        self.run(model, deadline).map_err(|e| format!("nuXmv: {e}"))
    }

    fn run(&self, model: String, deadline: Instant) -> io::Result<Status> {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Ok(Status::Timeout);
        }
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("model.smv"), model)?;
        let status = self.stage(
            dir.path(),
            "go\ncheck_ltlspec",
            remaining.min(Duration::from_secs(2)),
        )?;
        let remaining = deadline.saturating_duration_since(Instant::now());
        if status != Status::Timeout || remaining.is_zero() {
            return Ok(status);
        }
        self.stage(
            dir.path(),
            "flatten_hierarchy\nencode_variables\nbuild_boolean_model\ncheck_ltlspec_ic3",
            remaining,
        )
    }
    fn stage(&self, dir: &Path, commands: &str, timeout: Duration) -> io::Result<Status> {
        if timeout.is_zero() {
            return Ok(Status::Timeout);
        }
        let start = Instant::now();
        fs::write(
            dir.join("script"),
            format!("read_model -i model.smv\n{commands}\nquit\n"),
        )?;
        let log = dir.join("stdout");
        let err = dir.join("stderr");
        let exe = if self.executable.components().count() > 1 {
            self.executable.canonicalize()?
        } else {
            self.executable.clone()
        };
        let mut child = Command::new(exe)
            .current_dir(dir)
            // Equal shift pipelines in separate variable banks can otherwise
            // require exponential BDDs solely because of declaration order.
            .args(["-source", "script", "-s", "-dcx", "-dynamic"])
            .process_group(0)
            .stdin(Stdio::null())
            .stdout(fs::File::create(&log)?)
            .stderr(fs::File::create(&err)?)
            .spawn()?;
        let exit = loop {
            match child.try_wait() {
                Ok(Some(exit)) => break exit,
                Ok(None) if start.elapsed() < timeout => std::thread::sleep(
                    Duration::from_millis(2).min(timeout.saturating_sub(start.elapsed())),
                ),
                result => {
                    // The unreaped child leads a private process group (wrappers may fork).
                    if unsafe { libc::killpg(child.id() as _, libc::SIGKILL) } != 0 {
                        child.kill()?;
                    }
                    child.wait()?;
                    result?;
                    return Ok(Status::Timeout);
                }
            }
        };
        let diagnostic = || fs::read_to_string(err).unwrap_or_default();
        if !exit.success() {
            return Err(io::Error::other(format!("{exit}: {}", diagnostic())));
        }
        let mut status = None;
        for line in BufReader::new(fs::File::open(log)?).lines() {
            let line = line?;
            if let Some(text) = line
                .strip_prefix("-- specification ")
                .or_else(|| line.strip_prefix("-- LTL specification "))
            {
                // Generated identifiers cannot contain " is "; reject nested delimiters.
                let verdict = match text.split_once(" is ") {
                    Some((s, "true")) if !s.trim().is_empty() => Status::Unsat,
                    Some((s, "false")) if !s.trim().is_empty() => Status::Sat,
                    _ => return Err(io::Error::other("malformed verdict")),
                };
                if status.replace(verdict).is_some() {
                    return Err(io::Error::other("multiple verdicts"));
                }
            }
        }
        status.ok_or_else(|| io::Error::other(format!("missing verdict: {}", diagnostic())))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renames_transitive_mutual_histories_as_simultaneous_assignments() {
        let history = |name: &str, initial, update: &str| History {
            name: name.into(),
            initial,
            update: update.parse().unwrap(),
        };
        let cells = [
            history("case", true, "p0 & next"),
            history("next", false, "case"),
            history("dead", false, "Y dead"),
        ];
        let m = Model::new(&cells, None, &Ltl::Atom("case".into()), None)
            .ok()
            .unwrap();
        assert_eq!(m.names.len(), 3);
        assert!(m.body.contains("init(h0) := TRUE;"));
        assert!(m.body.contains("next(h0) := (p0 & h1);"));
        assert!(m.body.contains("next(h1) := h0;"));
        assert!(!m.body.contains("dead"));
    }
}
