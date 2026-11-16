//! Joint phase scheduling over the atomic RTL transition relation.
mod config;
use super::*;
pub use config::{ClockConfig, ClockSpec};
use serde::Serialize;

#[derive(Clone, Debug, Serialize)]
pub struct ClockingInfo {
    pub clocks: Vec<ClockConfig>,
}

/// Position in a waveform, not a preparation/execution flag.
#[derive(Clone, Debug)]
pub struct ClockState {
    pub signal: SignalId,
    pub config: ClockConfig,
    pub current: Term,
    pub next: Term,
    /// Symbolic scheduler choice, shared only by explicitly associated clocks.
    /// Each global step advances at least one time base.
    pub advance: BoolTerm,
    held_inputs: BTreeSet<SignalId>,
}

impl ClockState {
    pub fn width(&self) -> u32 {
        32 - (self.config.period - 1).leading_zeros()
    }

    pub fn level(&self, f: &mut Formula, phase: Term) -> BoolTerm {
        let threshold = f.bits(self.width(), self.config.low_ticks.into());
        f.bv_compare("bvuge", phase, threshold)
    }

    pub fn successor(&self, f: &mut Formula) -> Term {
        let last = f.bits(self.width(), (self.config.period - 1).into());
        let wrap = f.eq(self.current.clone(), last);
        let one = f.bits(self.width(), 1);
        let increment = f.bv("bvadd", self.current.clone(), one);
        let zero = f.bits(self.width(), 0);
        let advanced = f.ite(wrap, zero, increment);
        f.ite(self.advance.clone(), advanced, self.current.clone())
    }

    pub fn edge_phase(&self, edge: EdgeKind) -> u32 {
        match edge {
            EdgeKind::PosEdge => self.config.low_ticks - 1,
            EdgeKind::NegEdge => self.config.period - 1,
            _ => unreachable!("sampling requires one edge"),
        }
    }

    fn phase_domain(&self, f: &mut Formula, phase: Term) -> BoolTerm {
        if self.config.period.is_power_of_two() {
            f.boolean(true)
        } else {
            let period = f.bits(self.width(), self.config.period.into());
            f.bv_compare("bvult", phase, period)
        }
    }

    fn bind_level(&self, f: &mut Formula, phase: Term, input: &Logic) -> BoolTerm {
        let level = self.level(f, phase);
        let one = f.bits(1, 1);
        let zero = f.bits(1, 0);
        let expected = f.ite(level, one, zero.clone());
        let payload = f.eq(input.payload(), expected);
        let known = f.eq(input.special(), zero);
        f.and(payload, known)
    }

    pub fn toggles(&self, f: &mut Formula) -> BoolTerm {
        let before = self.level(f, self.current.clone());
        let after = self.level(f, self.next.clone());
        let same = f.eq(before, after);
        f.not(same)
    }
}

#[derive(Clone, Debug)]
pub struct ClockModel {
    pub clocks: Vec<ClockState>,
    specs: Vec<ClockSpec>,
    async_events: BTreeSet<SignalId>,
}

impl ClockModel {
    pub fn specs(&self) -> &[ClockSpec] {
        &self.specs
    }

    pub fn clock(&self, signal: SignalId) -> Option<&ClockState> {
        self.clocks.iter().find(|c| c.signal == signal)
    }

    pub fn current_terms(&self) -> impl Iterator<Item = Term> + '_ {
        self.clocks.iter().map(|c| c.current.clone())
    }

    /// Connect adjacent global boundaries without allocating another clock state.
    pub fn link(&self, f: &mut Formula, next: &Self) -> BoolTerm {
        assert_eq!(self.specs, next.specs);
        let mut result = f.boolean(true);
        for (a, b) in self.clocks.iter().zip(&next.clocks) {
            let same = f.eq(a.next.clone(), b.current.clone());
            result = f.and(result, same);
        }
        result
    }

    pub(crate) fn domain(&self, f: &mut Formula, inputs: &[Input]) -> BoolTerm {
        let mut result = f.boolean(true);
        for clock in &self.clocks {
            let input = inputs.iter().find(|i| i.signal == clock.signal).unwrap();
            let valid = clock.phase_domain(f, clock.current.clone());
            let level = clock.bind_level(f, clock.current.clone(), &input.before);
            let valid = f.and(valid, level);
            result = f.and(result, valid);
        }
        result
    }

    pub(super) fn initial_constraint(&self, f: &mut Formula, inputs: &[Input]) -> BoolTerm {
        let mut result = self.domain(f, inputs);
        for clock in &self.clocks {
            let initial = if let Some(phase) = clock.config.initial_phase {
                let value = f.bits(clock.width(), phase.into());
                f.eq(clock.current.clone(), value)
            } else {
                f.boolean(true)
            };
            result = f.and(result, initial);
        }
        result
    }

    /// Unassigned data is held at every clock edge. Explicit ownership permits
    /// other domains' inputs to change. Asynchronous events retain the raw data
    /// stability rule, without freezing unrelated clock signals.
    pub(crate) fn hold_condition(
        &self,
        f: &mut Formula,
        inputs: &[Input],
        signal: SignalId,
    ) -> BoolTerm {
        let mut hold = f.boolean(false);
        for clock in &self.clocks {
            if clock.held_inputs.contains(&signal) {
                let toggle = clock.toggles(f);
                hold = f.or(hold, toggle);
            }
        }
        if !self.async_events.contains(&signal) {
            for input in inputs
                .iter()
                .filter(|i| self.async_events.contains(&i.signal))
            {
                let same = f.same_value(input.before.clone(), input.sampled.clone());
                let changed = f.not(same);
                hold = f.or(hold, changed);
            }
        }
        hold
    }

    pub(super) fn constraints(&self, f: &mut Formula, inputs: &[Input]) -> (BoolTerm, BoolTerm) {
        let domain = self.domain(f, inputs);
        let mut relation = domain.clone();
        // A global step advances at least one time base, not necessarily an edge.
        // Shared groups reuse the same term; unrelated clocks may still starve.
        let mut advances = f.boolean(false);
        for clock in &self.clocks {
            advances = f.or(advances, clock.advance.clone());
            let input = inputs.iter().find(|i| i.signal == clock.signal).unwrap();
            let value = clock.successor(f);
            let update = f.eq(clock.next.clone(), value);
            let level = clock.bind_level(f, clock.next.clone(), &input.sampled);
            let update = f.and(update, level);
            relation = f.and(relation, update);
        }
        relation = f.and(relation, advances);
        for input in inputs.iter().filter(|i| self.clock(i.signal).is_none()) {
            let hold = self.hold_condition(f, inputs, input.signal);
            let same = f.same_value(input.before.clone(), input.sampled.clone());
            let free = f.not(hold);
            let allowed = f.or(free, same);
            relation = f.and(relation, allowed);
        }
        (domain, relation)
    }
}

impl TransitionSystem {
    pub fn schedule_clocks(&mut self, design: &Design, specs: &[ClockSpec]) -> Result<()> {
        if specs.is_empty() {
            return Err(unsupported("specify the clock inputs in clocks"));
        }
        if let Some(model) = &self.clock_model {
            if model.specs == specs {
                return Ok(());
            }
            return Err(unsupported("cannot replace an allocated clock schedule"));
        }
        let resolve = |name: &str| -> Result<SignalId> {
            let mut matches = self
                .inputs
                .iter()
                .filter(|i| design.signal(i.signal).name == name);
            let input = matches
                .next()
                .ok_or_else(|| unsupported(format!("clock or domain input not found: {name}")))?;
            if matches.next().is_some() {
                return Err(unsupported(format!("input must resolve uniquely: {name}")));
            }
            Ok(input.signal)
        };
        let mut configs = Vec::new();
        let mut signals = BTreeSet::new();
        for spec in specs {
            let config = spec.resolve()?;
            let signal = resolve(&config.signal)?;
            if !signals.insert(signal) {
                return Err(unsupported("duplicate clock input"));
            }
            if self
                .inputs
                .iter()
                .find(|i| i.signal == signal)
                .unwrap()
                .before
                .width()
                != 1
            {
                return Err(unsupported(
                    "configured clock must be a scalar external input",
                ));
            }
            configs.push((signal, config));
        }
        let mut owners: BTreeMap<SignalId, BTreeSet<SignalId>> = BTreeMap::new();
        for (clock, config) in &configs {
            for name in &config.inputs {
                let signal = resolve(name)?;
                if signals.contains(&signal) {
                    return Err(unsupported(
                        "clock inputs cannot be assigned as domain data",
                    ));
                }
                owners.entry(signal).or_default().insert(*clock);
            }
        }
        let mut clocks = Vec::new();
        let mut advances = BTreeMap::<String, BoolTerm>::new();
        for (signal, config) in configs {
            let width = 32 - (config.period - 1).leading_zeros();
            let current = self
                .formula
                .input(format!("clock_{}_phase_current", config.signal), width);
            let next = self
                .formula
                .input(format!("clock_{}_phase_next", config.signal), width);
            let advance = if let Some(group) = &config.advance_group {
                advances
                    .entry(group.clone())
                    .or_insert_with(|| {
                        self.formula
                            .bool_input(format!("clock_{}_advance", signal.0))
                    })
                    .clone()
            } else {
                self.formula
                    .bool_input(format!("clock_{}_advance", signal.0))
            };
            let held_inputs = self
                .inputs
                .iter()
                .filter(|i| !signals.contains(&i.signal))
                .filter(|i| {
                    owners
                        .get(&i.signal)
                        .is_none_or(|set| set.contains(&signal))
                })
                .map(|i| i.signal)
                .collect();
            clocks.push(ClockState {
                signal,
                config,
                current,
                next,
                advance,
                held_inputs,
            });
        }
        self.clock_model = Some(ClockModel {
            clocks,
            specs: specs.to_vec(),
            async_events: self.event_inputs.difference(&signals).copied().collect(),
        });
        Ok(())
    }

    pub fn clocking_info(&self, _design: &Design) -> Option<ClockingInfo> {
        self.clock_model.as_ref().map(|m| ClockingInfo {
            clocks: m.clocks.iter().map(|c| c.config.clone()).collect(),
        })
    }

    pub fn clock_progresses(&self, signal: SignalId) -> bool {
        self.clock_model.as_ref().is_some_and(|model| {
            model.clock(signal).is_some_and(|clock| {
                // Nonempty advancement forces a sole time base on every step.
                // With several time bases, only an explicit justice premise
                // guarantees progress for this particular group.
                model
                    .clocks
                    .iter()
                    .all(|other| other.advance == clock.advance)
                    || model
                        .clocks
                        .iter()
                        .any(|other| other.advance == clock.advance && other.config.progress)
            })
        })
    }

    /// Conjoined with T0 by verification entry points. Startup sequences use raw events.
    pub fn clock_constraints(&mut self) -> (BoolTerm, BoolTerm) {
        match &self.clock_model {
            Some(model) => model.constraints(&mut self.formula, &self.inputs),
            None => (self.formula.boolean(true), self.formula.boolean(true)),
        }
    }
}
