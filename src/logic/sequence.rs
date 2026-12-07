//! Host-side PSL for a nonempty sequence of runs of sampled Boolean tests.
//! Keeping tests as formulas lets Spot rename APs exactly as for plain LTL.
use super::ltl::Ltl;
use std::fmt;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(super) struct Run {
    pub(super) test: Ltl,
    pub(super) min: u32,
    pub(super) max: Option<u32>,
}

impl Run {
    pub(super) fn new(test: Ltl, min: u32, max: Option<u32>) -> Result<Self, String> {
        // The existing source adapter bounds temporal counts to control work.
        if min > 256 || max.is_some_and(|k| k > 256) {
            return Err("sequence repetition exceeds the export bound (256)".into());
        }
        Ok(Self { test, min, max })
    }

    fn render(&self, min: u32, max: Option<u32>) -> String {
        let test = format!("({})", self.test);
        match max {
            Some(1) if min == 1 => test,
            Some(n) if min == n => format!("{test}[*{n}]"),
            Some(n) => format!("{test}[*{min}..{n}]"),
            None => format!("{test}[*{min}..]"),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(super) enum Binding {
    Strong,
    Weak,
    /// Universal implication at *each* nonempty match endpoint.
    Suffix(Ltl),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Sequence {
    pub(super) runs: Vec<Run>,
    pub(super) binding: Binding,
    pub(super) interrupt: Option<Ltl>,
}

impl Sequence {
    pub(super) fn operands(&self) -> impl Iterator<Item = &Ltl> {
        self.runs
            .iter()
            .map(|r| &r.test)
            .chain(self.interrupt.iter())
            .chain(match &self.binding {
                Binding::Suffix(tail) => Some(tail),
                _ => None,
            })
    }

    pub(super) fn map(&self, mut f: impl FnMut(&Ltl) -> Ltl) -> Self {
        let mut s = self.clone();
        for r in &mut s.runs {
            r.test = f(&r.test);
        }
        s.interrupt = s.interrupt.as_ref().map(&mut f);
        if let Binding::Suffix(tail) = &mut s.binding {
            *tail = f(tail);
        }
        s
    }
}

impl fmt::Display for Sequence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let runs: Vec<_> = self.runs.iter().map(|r| r.render(r.min, r.max)).collect();
        let word = runs.join(";");
        if let Binding::Suffix(tail) = &self.binding {
            return match &self.interrupt {
                Some(c) => write!(f, "({{{{{word}}} && {{1;(!{c})[*]}}}} |-> {tail})"),
                None => write!(f, "({{{word}}} |-> {tail})"),
            };
        }
        let strength = if self.binding == Binding::Strong {
            "!"
        } else {
            ""
        };
        let Some(c) = &self.interrupt else {
            return write!(f, "{{{word}}}{strength}");
        };
        // An unconstrained unbounded leading wait admits every finite prefix.
        if self.runs[0].test == Ltl::Constant(true) && self.runs[0].max.is_none() {
            return write!(f, "({{{word}}}{strength} | (X (F {c})))");
        }
        // A pulse cancels a still-viable attempt, not a past failure. A proper
        // prefix stops inside a run, before one of its remaining letters. Each
        // later test can be met on the IEEE top padding (tests are positive
        // host APs, including separately bound SV logical-negation tests).
        let mut prefixes = Vec::new();
        for (i, r) in self.runs.iter().enumerate() {
            if r.max == Some(0) {
                continue;
            }
            let mut prefix = runs[..i].to_vec();
            if r.max != Some(1) {
                prefix.push(r.render(0, r.max.map(|n| n - 1)));
            }
            // A cancellation before consuming a sample predates this attempt.
            if prefix.is_empty() {
                continue;
            }
            prefixes.push(format!("{{{}}}", prefix.join(";")));
        }
        if prefixes.is_empty() {
            return write!(f, "{{{word}}}{strength}");
        }
        // The first sample sees 'disabled', not the interrupt from the gap
        // BEFORE this attempt. Require at least one consumed sample before c.
        write!(
            f,
            "({{{word}}}{strength} | {{{{{{{}}};{c}}} && {{1;1[+]}}}}!)",
            prefixes.join(" | ")
        )
    }
}
