use std::collections::BTreeMap;
use std::fmt::{Display, Formatter, Write};

use super::{BoolTerm, Formula, Logic, TransitionSystem};
use crate::vir::{Design, EdgeKind, ProcessId, SignalId};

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
    pub relation: BoolTerm,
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
        if !self.racing_processes.is_empty() {
            writeln!(out, "Racing processes (partial-order edge guards: vig_observe=\"schedule_before\", vig_of=\"<A>:<B>\"):").unwrap();
            for p in &self.racing_processes {
                writeln!(out, "  {} (cluster {})", p.label, p.cluster).unwrap();
            }
        }
        let mut roots = vec![self.input_protocol.clone().into()];
        writeln!(out, "Undriven nets: {:?}", self.net_semantics).unwrap();
        writeln!(out, "External input domain: {:?}", self.input_domain).unwrap();
        writeln!(
            out,
            "Joint phase clock schedule: {:?}",
            self.clocking_info(design)
        )
        .unwrap();
        if let Some(model) = &self.clock_model {
            let (domain, schedule) = model.constraints(&mut self.formula.clone(), &self.inputs);
            writeln!(out, "Clock domain: {domain}; running schedule: {schedule}").unwrap();
            roots.extend([domain.into(), schedule.into()]);
            for clock in &model.clocks {
                writeln!(
                    out,
                    "Clock {}: phase={}, next={}, advance={}",
                    clock.config.signal, clock.current, clock.next, clock.advance
                )
                .unwrap();
                if let Some(gap) = &clock.gap {
                    writeln!(out, "  interval gap={}, next={}", gap.current, gap.next).unwrap();
                    roots.extend([gap.current.clone(), gap.next.clone()]);
                }
                roots.extend([
                    clock.current.clone(),
                    clock.next.clone(),
                    clock.advance.clone().into(),
                ]);
            }
        }
        writeln!(out, "Encoding (special,payload): 00=0, 01=1, 10=X, 11=Z").unwrap();
        writeln!(out, "Raw startup input protocol: {}", self.input_protocol).unwrap();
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
        for (index, history) in self.histories.iter().enumerate() {
            writeln!(out, "History H{index}: operands={:?}, depth={}, clock={} {:?}, before=({}, {}), after=({}, {}), next=({}, {}) [payload, special]",
                history.operands, history.depth, design.signal(history.clock).name, history.edge,
                history.before.payload(), history.before.special(), history.after.payload(), history.after.special(),
                history.value.payload(), history.value.special()).unwrap();
            roots.extend([
                history.before.payload(),
                history.before.special(),
                history.after.payload(),
                history.after.special(),
                history.value.payload(),
                history.value.special(),
            ]);
        }
        for (&id, start) in &self.assertion_starts {
            writeln!(
                out,
                "  directive {} [{}] starts on step: {start}",
                id.0,
                design.property(id).name
            )
            .unwrap();
            roots.push(start.clone().into());
        }
        for edge in &self.transitions {
            writeln!(out, "{}: S0 -> S0; relation={}", edge.id, edge.relation).unwrap();
            roots.push(edge.relation.clone().into());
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
                roots.push(event.guard.clone().into());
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

/// Detect an edge between two settled scalar values, before clocked writes.
pub fn event_condition(
    f: &mut Formula,
    old: &Logic,
    new: &Logic,
    edge: EdgeKind,
) -> super::Result<BoolTerm> {
    if old.width() != 1 || new.width() != 1 {
        return Err(super::unsupported("event clock must be scalar"));
    }
    let level = match edge {
        EdgeKind::PosEdge => 0,
        EdgeKind::NegEdge => 1,
        EdgeKind::BothEdges => {
            let rise = event_condition(f, old, new, EdgeKind::PosEdge)?;
            let fall = event_condition(f, old, new, EdgeKind::NegEdge)?;
            return Ok(f.or(rise, fall));
        }
        _ => return Err(super::unsupported("expected a rising or falling event")),
    };
    let old_level = f.logic_known(1, level, false);
    let new_level = f.logic_known(1, 1 - level, false);
    let old_is_level = f.same_value(old.clone(), old_level.clone());
    let new_is_old = f.same_value(new.clone(), old_level);
    let changed_from_level = f.not(new_is_old);
    let a = f.and(old_is_level, changed_from_level);
    let old_is_new = f.same_value(old.clone(), new_level.clone());
    let old_not_new = f.not(old_is_new);
    let new_is_level = f.same_value(new.clone(), new_level);
    let b = f.and(old_not_new, new_is_level);
    Ok(f.or(a, b))
}
