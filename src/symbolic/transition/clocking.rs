//! Joint phase scheduling over the atomic RTL transition relation.
mod config;
use super::*;
pub use config::{ClockConfig, ClockEdges, ClockInterval, ClockSpec};
use serde::Serialize;

#[derive(Clone, Debug, Serialize)]
pub struct ClockingInfo {
    pub reset_mode: ResetMode,
    pub resets: Vec<ResetConfig>,
    pub clocks: Vec<ClockConfig>,
}

const PHASE_PERIOD: u32 = 4;
const PHASE_LOW: u32 = 2;

#[derive(Clone, Debug)]
pub struct GapState {
    pub current: Term,
    pub next: Term,
    pub(crate) successor: Term,
    domain: BoolTerm,
    bounds: BoolTerm,
    initial: BoolTerm,
}

impl GapState {
    fn new(f: &mut Formula, child: &ClockState, parent: &ClockState, iv: &ClockInterval) -> Self {
        let width = iv.gap_width();
        let name = child.signal.0;
        let current = f.input(format!("clock_{name}_gap_current"), width);
        let next = f.input(format!("clock_{name}_gap_next"), width);
        let domain = if (iv.max_edges + 1).is_power_of_two() {
            f.boolean(true)
        } else {
            let max = f.bits(width, iv.max_edges.into());
            f.bv_compare("bvule", current.clone(), max)
        };
        let initial = if let Some(g) = iv.initial_gap {
            let value = f.bits(width, g.into());
            f.eq(current.clone(), value)
        } else {
            f.boolean(true)
        };

        // Count a coincident reference edge before checking/resetting the gap.
        // The carry bit prevents an extra edge at the maximum from wrapping to zero.
        let ref_edge = parent.edge_event(f, iv.reference_edges);
        let child_edge = child.edge_event(f, iv.child_edges);
        let count = f.resize(current.clone(), width + 1, false);
        let one = f.bits(width + 1, 1);
        let increment = f.bv("bvadd", count.clone(), one);
        let effective = f.ite(ref_edge, increment, count);
        let min = f.bits(width + 1, iv.min_edges.into());
        let max = f.bits(width + 1, iv.max_edges.into());
        let ready = f.bv_compare("bvuge", effective.clone(), min);
        let idle = f.not(child_edge.clone());
        let lower = f.or(idle, ready);
        let upper = f.bv_compare("bvule", effective.clone(), max);
        let bounds = f.and(lower, upper);
        let count = f.extract(effective, width - 1, 0);
        let zero = f.bits(width, 0);
        let successor = f.ite(child_edge, zero, count);
        Self {
            current,
            next,
            successor,
            domain,
            bounds,
            initial,
        }
    }
}

/// Position in a waveform, not a preparation/execution flag.
#[derive(Clone, Debug)]
pub struct ClockState {
    pub signal: SignalId,
    pub config: ClockConfig,
    pub current: Term,
    pub next: Term,
    pub gap: Option<GapState>,
    component: usize,
    /// Independent choice for this clock.
    /// Each global step advances at least one time base.
    pub advance: BoolTerm,
    held_inputs: BTreeSet<SignalId>,
}

impl ClockState {
    pub fn width(&self) -> u32 {
        2
    }

    pub fn level(&self, f: &mut Formula, phase: Term) -> BoolTerm {
        let threshold = f.bits(self.width(), PHASE_LOW.into());
        f.bv_compare("bvuge", phase, threshold)
    }

    pub fn successor(&self, f: &mut Formula) -> Term {
        let one = f.bits(self.width(), 1);
        let increment = f.bv("bvadd", self.current.clone(), one);
        f.ite(self.advance.clone(), increment, self.current.clone())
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
        self.edge_event(f, ClockEdges::BothEdges)
    }

    pub fn edge_event(&self, f: &mut Formula, kind: ClockEdges) -> BoolTerm {
        let phase = f.bits(self.width(), 1);
        let rising = f.eq(self.current.clone(), phase);
        let eligible = match kind {
            ClockEdges::Posedge => rising,
            ClockEdges::BothEdges => {
                let phase = f.bits(self.width(), 3);
                let falling = f.eq(self.current.clone(), phase);
                f.or(rising, falling)
            }
        };
        f.and(self.advance.clone(), eligible)
    }
}

#[derive(Clone, Debug)]
pub struct ClockModel {
    pub clocks: Vec<ClockState>,
    progress_components: BTreeSet<usize>,
    specs: Vec<ClockSpec>,
    rate_owners: BTreeMap<SignalId, usize>,
    pub(crate) locked_resets: BTreeMap<SignalId, bool>,
    async_events: BTreeSet<SignalId>,
}

impl ClockModel {
    pub fn specs(&self) -> &[ClockSpec] {
        &self.specs
    }

    pub fn clock(&self, signal: SignalId) -> Option<&ClockState> {
        self.clocks.iter().find(|c| c.signal == signal)
    }

    pub fn component_id(&self, signal: SignalId) -> Option<SignalId> {
        self.clock(signal).map(|c| self.clocks[c.component].signal)
    }

    /// Roots of components with guaranteed progress, in declaration order.
    pub fn progress_representatives(&self) -> impl Iterator<Item = &ClockState> {
        self.progress_components
            .iter()
            .map(|&root| &self.clocks[root])
    }

    fn pairs(&self) -> impl Iterator<Item = (&Term, &Term)> {
        self.clocks.iter().flat_map(|c| {
            std::iter::once((&c.current, &c.next))
                .chain(c.gap.iter().map(|g| (&g.current, &g.next)))
        })
    }

    pub fn state_pairs(&self) -> Vec<(Term, Term)> {
        self.pairs().map(|(a, b)| (a.clone(), b.clone())).collect()
    }

    pub fn current_terms(&self) -> impl Iterator<Item = Term> + '_ {
        self.pairs().map(|(a, _)| a.clone())
    }

    /// Connect adjacent global boundaries without allocating another clock state.
    pub fn link(&self, f: &mut Formula, next: &Self) -> BoolTerm {
        assert_eq!(self.specs, next.specs);
        assert_eq!(self.locked_resets, next.locked_resets);
        let mut result = f.boolean(true);
        for ((_, after), before) in self.pairs().zip(next.current_terms()) {
            let same = f.eq(after.clone(), before);
            result = f.and(result, same);
        }
        result
    }

    pub(crate) fn domain(&self, f: &mut Formula, inputs: &[Input]) -> BoolTerm {
        let mut result = f.boolean(true);
        for clock in &self.clocks {
            let input = inputs.iter().find(|i| i.signal == clock.signal).unwrap();
            if let Some(gap) = &clock.gap {
                result = f.and(result, gap.domain.clone());
            }
            let level = clock.bind_level(f, clock.current.clone(), &input.before);
            result = f.and(result, level);
        }
        for (&id, &inactive) in &self.locked_resets {
            let input = inputs.iter().find(|i| i.signal == id).unwrap();
            let value = f.logic_known(1, inactive.into(), false);
            let released = f.same_value(input.before.clone(), value);
            result = f.and(result, released);
        }
        result
    }

    pub(super) fn initial_constraint(&self, f: &mut Formula, inputs: &[Input]) -> BoolTerm {
        let mut result = self.domain(f, inputs);
        for clock in &self.clocks {
            if let Some(gap) = &clock.gap {
                result = f.and(result, gap.initial.clone());
            }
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
        if let Some(&owner) = self.rate_owners.get(&signal) {
            let clock = &self.clocks[owner];
            let edge = clock.edge_event(f, clock.config.rate_edges);
            return f.not(edge);
        }
        let mut hold = f.boolean(false);
        for clock in &self.clocks {
            if clock.held_inputs.contains(&signal) {
                let stable = if let Some(phase) = clock.config.change_phase
                    && !self.async_events.contains(&signal)
                {
                    let phase = f.bits(clock.width(), phase.into());
                    let at_phase = f.eq(clock.current.clone(), phase);
                    let changes_allowed = f.and(clock.advance.clone(), at_phase);
                    f.not(changes_allowed)
                } else {
                    clock.toggles(f)
                };
                hold = f.or(hold, stable);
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
        let mut advances = f.boolean(false);
        for clock in &self.clocks {
            if let Some(gap) = &clock.gap {
                let update = f.eq(gap.next.clone(), gap.successor.clone());
                relation = f.and(relation, gap.bounds.clone());
                relation = f.and(relation, update);
            }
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
            if let Some(&inactive) = self.locked_resets.get(&input.signal) {
                let value = f.logic_known(1, inactive.into(), false);
                let released = f.same_value(input.sampled.clone(), value);
                relation = f.and(relation, released);
                continue;
            }
            let hold = self.hold_condition(f, inputs, input.signal);
            let same = f.same_value(input.before.clone(), input.sampled.clone());
            let free = f.not(hold);
            let allowed = f.or(free, same);
            relation = f.and(relation, allowed);
        }
        (domain, relation)
    }
}

/// Resolve forward references and find the unique root of each clock's tree.
fn interval_forest(
    configs: &[(SignalId, ClockConfig)],
) -> Result<(Vec<Option<usize>>, Vec<usize>)> {
    let names: BTreeMap<_, _> = configs
        .iter()
        .enumerate()
        .map(|(i, (_, c))| (c.signal.as_str(), i))
        .collect();
    let parents: Vec<Option<usize>> = configs
        .iter()
        .map(|(_, c)| {
            c.interval
                .as_ref()
                .map(|iv| {
                    names.get(iv.reference.as_str()).copied().ok_or_else(|| {
                        unsupported(format!("unknown reference clock: {}", iv.reference))
                    })
                })
                .transpose()
        })
        .collect::<Result<_>>()?;
    // A single-parent forest has one root per progress component.
    let mut roots = vec![None; configs.len()];
    let mut visiting = vec![false; configs.len()];
    for i in 0..configs.len() {
        let mut path = Vec::new();
        let mut node = i;
        let root = loop {
            if let Some(root) = roots[node] {
                break root;
            }
            if visiting[node] {
                return Err(unsupported("cycle in clock interval references"));
            }
            visiting[node] = true;
            path.push(node);
            let Some(parent) = parents[node] else {
                break node;
            };
            node = parent;
        };
        for n in path {
            roots[n] = Some(root);
        }
    }
    Ok((parents, roots.into_iter().map(Option::unwrap).collect()))
}

pub(super) fn rate_owners(
    design: &Design,
    specs: &[ClockSpec],
) -> Result<BTreeMap<SignalId, usize>> {
    let mut owners = BTreeMap::new();
    for (i, spec) in specs.iter().enumerate() {
        let ClockSpec::Config(config) = spec else {
            continue;
        };
        for name in &config.rate_inputs {
            if name.trim().is_empty()
                || specs.iter().any(|c| {
                    c.name() == name || matches!(c, ClockSpec::Config(c) if c.inputs.contains(name))
                })
            {
                return Err(unsupported(format!(
                    "rate_inputs require nonempty data names distinct from clocks and inputs: '{name}'"
                )));
            }
            let mut ids = design
                .top_input_signals()
                .filter(|&id| design.signal(id).name == *name);
            let id = ids.next().ok_or_else(|| {
                unsupported(format!("rate_input is not a top-level input: {name}"))
            })?;
            if ids.next().is_some() || owners.insert(id, i).is_some() {
                return Err(unsupported(format!(
                    "ambiguous or duplicate rate_input: {name}"
                )));
            }
        }
    }
    Ok(owners)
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
        ResetConfig::validate(&self.resets, specs)?;
        let mut locked_resets = BTreeMap::new();
        for reset in &self.resets {
            let id = reset.resolve(design)?;
            if self.reset_mode == ResetMode::Locked {
                locked_resets.insert(id, reset.active_level == 0);
            }
        }
        let rate_owners = rate_owners(design, specs)?;
        if !self.rate_inputs.iter().eq(rate_owners.keys()) {
            return Err(unsupported(
                "clock schedule rate_inputs differ from those used for RTL construction",
            ));
        }
        if let Some(&id) = self.rate_inputs.intersection(&self.event_inputs).next() {
            return Err(unsupported(format!(
                "asynchronous event input {} cannot be a rate_input",
                design.signal(id).name
            )));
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
            if !design.top_input_signals().any(|id| id == signal)
                || !matches!(&design.signal(signal).ty, VirType::Integral { width, .. } if width.get() == 1)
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
        let (parents, roots) = interval_forest(&configs)?;
        let mut clocks = Vec::new();
        for ((signal, config), component) in configs.into_iter().zip(roots) {
            let current = self
                .formula
                .input(format!("clock_{}_phase_current", signal.0), 2);
            let next = self
                .formula
                .input(format!("clock_{}_phase_next", signal.0), 2);
            let advance = self
                .formula
                .bool_input(format!("clock_{}_advance", signal.0));
            let held_inputs = self
                .inputs
                .iter()
                .filter(|i| !signals.contains(&i.signal) && !rate_owners.contains_key(&i.signal))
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
                gap: None,
                component,
                held_inputs,
            });
        }
        // Allocate all waveforms first: references may be declared after children.
        for (i, parent) in parents.into_iter().enumerate() {
            if let Some(p) = parent {
                let child = &clocks[i];
                clocks[i].gap = Some(GapState::new(
                    &mut self.formula,
                    child,
                    &clocks[p],
                    child.config.interval.as_ref().unwrap(),
                ));
            }
        }
        let mut progress_components: BTreeSet<_> = clocks
            .iter()
            .filter(|c| c.config.progress)
            .map(|c| c.component)
            .collect();
        // One component cannot starve: some phase advances on every global step.
        if clocks.iter().all(|c| c.component == clocks[0].component) {
            progress_components.insert(clocks[0].component);
        }
        self.clock_model = Some(ClockModel {
            clocks,
            progress_components,
            rate_owners,
            specs: specs.to_vec(),
            async_events: self
                .event_inputs
                .difference(&signals)
                .filter(|id| !locked_resets.contains_key(id))
                .copied()
                .collect(),
            locked_resets,
        });
        Ok(())
    }

    pub fn clocking_info(&self, _design: &Design) -> Option<ClockingInfo> {
        self.clock_model.as_ref().map(|m| ClockingInfo {
            resets: self.resets.clone(),
            reset_mode: self.reset_mode,
            clocks: m.clocks.iter().map(|c| c.config.clone()).collect(),
        })
    }

    pub fn clock_progresses(&self, signal: SignalId) -> bool {
        self.clock_model.as_ref().is_some_and(|model| {
            model
                .clock(signal)
                .is_some_and(|c| model.progress_components.contains(&c.component))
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
