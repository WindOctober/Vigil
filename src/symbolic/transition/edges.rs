use std::collections::BTreeMap;
use std::fmt::{Display, Formatter, Write};

use super::{Logic, Term, TransitionSystem};
use crate::vir::{Design, ProcessId, SignalId};

/// Local to the concrete transition catalog of one elaborated design.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct TransitionId(pub u32);

impl Display for TransitionId {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "T{}", self.0)
    }
}

impl std::str::FromStr for TransitionId {
    type Err = String;
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let value = text
            .strip_prefix('T')
            .and_then(|s| s.parse::<u32>().ok())
            .map(Self)
            .ok_or_else(|| format!("invalid concrete transition ID: {text}"))?;
        if value.to_string() != text {
            return Err(format!("noncanonical concrete transition ID: {text}"));
        }
        Ok(value)
    }
}

/// A complete global state relation, not an individual process or control-flow path.
/// Conditions, event detection, and simultaneous updates remain inside its formulas.
#[derive(Clone, Debug)]
pub struct TransitionEdge {
    pub id: TransitionId,
    pub relation: Term,
    /// Every stored signal has a post-state expression, including unchanged storage.
    pub updates: BTreeMap<SignalId, Logic>,
    /// Scheduling provenance; these processes need not all fire on a given step.
    pub processes: Vec<ProcessId>,
}

impl TransitionSystem {
    /// Diagnostic DAG notation, not SMT-LIB. Shared terms are printed once.
    pub fn describe_transitions(&self, design: &Design) -> String {
        let mut out = String::from(
            "Concrete transition catalog: one control location S0; atomic settled-input steps\n",
        );
        let mut roots = vec![self.input_protocol.clone()];
        writeln!(out, "Encoding (special,payload): 00=0, 01=1, 10=X, 11=Z").unwrap();
        writeln!(out, "Input protocol: {}", self.input_protocol).unwrap();
        for input in &self.inputs {
            writeln!(
                out,
                "Input {}: before=({}, {}), after=({}, {}) [payload, special]",
                design.signal(input.signal).name,
                input.before.payload(),
                input.before.special(),
                input.sampled.payload(),
                input.sampled.special()
            )
            .unwrap();
            roots.extend([
                input.before.payload(),
                input.before.special(),
                input.sampled.payload(),
                input.sampled.special(),
            ]);
        }
        for edge in &self.transitions {
            writeln!(out, "{}: S0 -> S0; relation={}", edge.id, edge.relation).unwrap();
            roots.push(edge.relation.clone());
            for event in self
                .events
                .iter()
                .filter(|e| edge.processes.contains(&e.process))
            {
                writeln!(
                    out,
                    "  process P{}: timing={}, event={}",
                    event.process.0, event.timing.0, event.guard
                )
                .unwrap();
                roots.push(event.guard.clone());
            }
            for update in &self.updates {
                let value = edge.updates[&update.signal].clone();
                writeln!(
                    out,
                    "  {}: before=({}, {}); after=({}, {}) := ({}, {}) [payload, special]",
                    design.signal(update.signal).name,
                    update.before.payload(),
                    update.before.special(),
                    update.after.payload(),
                    update.after.special(),
                    value.payload(),
                    value.special()
                )
                .unwrap();
                roots.extend([
                    update.before.payload(),
                    update.before.special(),
                    update.after.payload(),
                    update.after.special(),
                    value.payload(),
                    value.special(),
                ]);
            }
        }
        out.push_str(&self.formula.describe(&roots));
        out
    }
}
