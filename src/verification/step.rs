//! A constrained global step shared by property observers and proof checkers.
//! This composes existing RTL semantics; it does not execute an extra cycle.
use std::collections::HashMap;

use crate::environment::Contract;
use crate::solver::{Error, Result};
use crate::symbolic::formula::{BoolTerm, Formula, Term};
use crate::symbolic::logic::Logic;
use crate::symbolic::transition::{TransitionSystem, event_condition};
use crate::vir::{Design, EdgeKind, SignalId};

pub struct PreparedStep {
    pub system: TransitionSystem,
    pub initial: BoolTerm,
    /// Legal source clock phases and levels, independent of the target property.
    pub domain: BoolTerm,
}

impl PreparedStep {
    /// Use a paired design/contract and a scheduled system containing every
    /// contract expression. `initial` is trusted setup over that system's
    /// source symbols, not an assumption supplied by a proof certificate.
    pub fn new(
        design: &Design,
        contract: &Contract,
        raw: &TransitionSystem,
        initial: BoolTerm,
    ) -> Result<Self> {
        let mut system = raw.clone();
        let clock_model = system
            .clock_model
            .clone()
            .ok_or_else(|| Error("clock schedule is required".into()))?;
        let mut premises =
            crate::environment::step_constraints(design, contract, &mut system).map_err(Error)?;
        for condition in &contract.assumptions {
            for frame in [&system.pre_expressions, &system.post_expressions] {
                let holds = system.formula.is_true(frame[&condition.expression].clone());
                premises = system.formula.and(premises, holds);
            }
        }
        let domain = clock_model.domain(&mut system.formula, &system.inputs);
        let map = replacements(&mut system);
        let f = &mut system.formula;
        let relation = f.and(system.relation.clone(), premises.clone());
        system.relation = substitute(f, relation, &map);
        system.input_protocol = substitute(f, system.input_protocol.clone(), &map);
        system.declaration_initial = substitute(f, system.declaration_initial.clone(), &map);
        // Preserve individual transition selections, not just their union.
        for edge in &mut system.transitions {
            let relation = f.and(edge.relation.clone(), premises.clone());
            edge.relation = substitute(f, relation, &map);
            for value in edge.updates.values_mut() {
                *value = replace(f, value, &map);
            }
        }
        let initial = substitute(f, initial, &map);
        let domain = substitute(f, domain, &map);
        for frame in [
            &mut system.pre_expressions,
            &mut system.expressions,
            &mut system.post_expressions,
        ] {
            for value in frame.values_mut() {
                *value = replace(f, value, &map);
            }
        }
        for value in system.combinational.values_mut() {
            *value = replace(f, value, &map);
        }
        for pulse in system.commit_pulses.values_mut() {
            *pulse = substitute(f, pulse.clone(), &map);
        }
        for event in &mut system.events {
            event.guard = substitute(f, event.guard.clone(), &map);
            for value in event.updates.values_mut() {
                *value = replace(f, value, &map);
            }
        }
        for update in &mut system.updates {
            update.after = replace(f, &update.after, &map);
            update.value = replace(f, &update.value, &map);
        }
        for history in &mut system.histories {
            history.after = replace(f, &history.after, &map);
            history.value = history.after.clone();
            history.sampled = replace(f, &history.sampled, &map);
            history.gate = history.gate.take().map(|g| substitute(f, g, &map));
            history.initial = replace(f, &history.initial, &map);
        }
        for input in &mut system.inputs {
            input.before = replace(f, &input.before, &map);
            input.sampled = replace(f, &input.sampled, &map);
        }
        for clock in &mut system.clock_model.as_mut().unwrap().clocks {
            if let Some(gap) = &mut clock.gap {
                gap.next = substitute(f, gap.next.clone(), &map);
            }
            clock.next = substitute(f, clock.next.clone(), &map);
        }
        Ok(Self {
            system,
            initial,
            domain,
        })
    }

    /// Event detection uses this step's two clock levels. Sampling expressions
    /// themselves come from `system.pre_expressions`, before RTL updates.
    pub fn sampling_event(&mut self, clock: SignalId, edge: EdgeKind) -> Result<BoolTerm> {
        if self
            .system
            .clock_model
            .as_ref()
            .unwrap()
            .clock(clock)
            .is_none()
        {
            return Err(Error("sampling clock must be configured".into()));
        }
        let input = self
            .system
            .inputs
            .iter()
            .find(|i| i.signal == clock)
            .unwrap();
        event_condition(
            &mut self.system.formula,
            &input.before,
            &input.sampled,
            edge,
        )
        .map_err(|e| Error(e.to_string()))
    }
}

/// Deterministic successors are expressions; unconstrained environment choices
/// remain symbols. Substitution is simultaneous, including held-input ITEs.
fn replacements(system: &mut TransitionSystem) -> HashMap<Term, Term> {
    let model = system.clock_model.as_ref().unwrap().clone();
    let f = &mut system.formula;
    let mut map = HashMap::new();
    for clock in &model.clocks {
        if let Some(gap) = &clock.gap {
            map.insert(gap.next.clone(), gap.successor.clone());
        }
        let next = clock.successor(f);
        map.insert(clock.next.clone(), next.clone());
        let input = system
            .inputs
            .iter()
            .find(|i| i.signal == clock.signal)
            .unwrap();
        for (phase, value) in [
            (clock.current.clone(), &input.before),
            (next, &input.sampled),
        ] {
            let level = clock.level(f, phase);
            let one = f.logic_known(1, 1, false);
            let zero = f.logic_known(1, 0, false);
            let derived = f.logic_ite(level, one, zero);
            bind(&mut map, value, &derived);
        }
    }
    for input in &system.inputs {
        if model.clock(input.signal).is_none() && !model.locked_resets.contains_key(&input.signal) {
            let held = model.hold_condition(f, &system.inputs, input.signal);
            let held = substitute(f, held, &map);
            let value = f.logic_ite(held, input.before.clone(), input.sampled.clone());
            bind(&mut map, &input.sampled, &value);
        }
    }
    // Ordered reads can refer to other post-state words. Keep those update
    // equations relational rather than inlining them in storage-ID order.
    if system.racing_processes.is_empty() {
        for update in &system.updates {
            let value = replace(f, &update.value, &map);
            bind(&mut map, &update.after, &value);
        }
    }
    for history in &system.histories {
        let value = replace(f, &history.value, &map);
        bind(&mut map, &history.after, &value);
    }
    map
}

pub(crate) fn bind(map: &mut HashMap<Term, Term>, from: &Logic, to: &Logic) {
    map.insert(from.payload(), to.payload());
    if matches!(
        from.special().node(),
        crate::symbolic::formula::Node::Input(_)
    ) {
        map.insert(from.special(), to.special());
    }
}

pub(crate) fn substitute<T>(f: &mut Formula, term: T, map: &HashMap<Term, Term>) -> T
where
    T: Clone + Into<Term> + TryFrom<Term>,
    <T as TryFrom<Term>>::Error: std::fmt::Debug,
{
    f.substitute(&[term], map).remove(0)
}

pub(crate) fn replace(f: &mut Formula, value: &Logic, map: &HashMap<Term, Term>) -> Logic {
    Logic {
        payload: substitute(f, value.payload(), map),
        special: substitute(f, value.special(), map),
        ..value.clone()
    }
}
