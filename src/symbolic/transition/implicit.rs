//! Outer `always @*` regions in the settled-boundary model. A sensitivity
//! change wakes the block; a read while evaluating its body need not wake it.
use super::*;
use crate::symbolic::state::StorageId;

#[derive(Clone)]
pub(super) struct Region {
    pub process: ProcessId,
    pub timing: TimingId,
    pub body: StatementId,
    pub reads: Vec<SignalId>,
    pub layer: usize,
}

impl Builder<'_> {
    /// Order event regions by the values they consume, including through ports
    /// and ordinary combinational drivers. A layer is not a clock step.
    pub(super) fn validate_implicit_regions(&mut self) -> Result<()> {
        if self.implicit.is_empty() {
            return Ok(());
        }
        let writers: BTreeMap<_, _> = self
            .implicit
            .iter()
            .flat_map(|r| {
                self.process_writes[&r.process]
                    .iter()
                    .map(move |&id| (id, r.process))
            })
            .collect();
        let outputs: BTreeSet<_> = writers.keys().copied().collect();
        let mut dependencies = BTreeMap::new();
        for region in &self.implicit {
            let own = &self.process_writes[&region.process];
            for id in own {
                if self.drivers.contains_key(id)
                    || self
                        .process_writes
                        .iter()
                        .any(|(p, w)| *p != region.process && w.contains(id))
                {
                    return Err(unsupported("@* output with multiple driver regions"));
                }
            }
            let effects = self.statement_effects(region.body)?;
            let mut cone = BTreeSet::new();
            let direct: BTreeSet<_> = region
                .reads
                .iter()
                .copied()
                .chain(effects.reads.iter().filter_map(|r| match r {
                    StorageId::Signal(id) => Some(*id),
                    _ => None,
                }))
                .collect();
            for &id in &direct {
                self.driver_cone(id, &mut cone)?;
            }
            if !cone.is_disjoint(own) {
                return Err(unsupported(
                    "feedback into @* through a combinational driver",
                ));
            }
            cone.extend(direct);
            let predecessors: BTreeSet<_> = cone
                .difference(own)
                .filter_map(|id| writers.get(id).copied())
                .collect();
            dependencies.insert(region.process, predecessors);
            self.implicit_reads.extend(cone);
        }
        let layers = dependency_layers(&dependencies, "combinational cycle between @* regions")?;
        for region in &mut self.implicit {
            region.layer = layers[&region.process];
        }
        self.implicit.sort_by_key(|r| r.layer);
        if self
            .driver_dependencies
            .values()
            .any(|deps| !deps.is_disjoint(&outputs))
        {
            return Err(unsupported(
                "latch driven by @* requires delta-cycle scheduling",
            ));
        }
        for (_, body) in &self.initials {
            let mut writes = BTreeSet::new();
            self.collect_writes(*body, &mut writes)?;
            if !writes.is_disjoint(&self.implicit_reads) || !writes.is_disjoint(&outputs) {
                return Err(unsupported(
                    "initial write affecting @* requires time-zero scheduling",
                ));
            }
        }
        Ok(())
    }

    /// A settled decoder depends only on its sensitive inputs, not on a
    /// previous activation. Classify each output separately: a sibling may latch.
    fn decoder_outputs(&mut self, region: &Region) -> Result<Vec<SignalId>> {
        use crate::symbolic::formula::{Node, reachable};
        let mut symbols = Formula::default();
        let mut allowed = std::collections::HashSet::new();
        let mut frame = self.comb_frame(region.process)?;
        for &id in &region.reads {
            if !self.process_writes[&region.process].contains(&id) {
                let ty = &self.design.signal(id).ty;
                let input = storage_input(&mut symbols, &format!("s{}", id.0), ty, true)?;
                allowed.extend([input.payload(), input.special()]);
                frame.signals.insert(id, input);
                frame
                    .assigned
                    .insert(id, assigned_constant(&mut self.formula, ty, true)?);
            }
        }
        self.execute(region.body, &mut frame, ExecutionContext::Combinational)?;
        let mut outputs = Vec::new();
        for id in &self.process_writes[&region.process] {
            let v = &frame.signals[id];
            if reachable(&[v.payload(), v.special()])
                .iter()
                .any(|t| matches!(t.node(), Node::Input(_)) && !allowed.contains(*t))
            {
                if region.layer != 0 {
                    return Err(unsupported(format!(
                        "stateful cascaded @* output {} requires delta-cycle scheduling",
                        self.design.signal(*id).name
                    )));
                }
            } else {
                outputs.push(*id);
            }
        }
        Ok(outputs)
    }

    /// Equations over the source boundary, not a synthetic time-zero event.
    /// Referencing an upstream output here shares its own boundary equation.
    pub(super) fn initial_decoders(&mut self) -> Result<BTreeMap<SignalId, Logic>> {
        let mut values = BTreeMap::new();
        for region in self.implicit.clone() {
            let outputs = self.decoder_outputs(&region)?;
            if !outputs.is_empty() {
                let state = self.implicit_body(&region)?;
                values.extend(
                    outputs
                        .into_iter()
                        .map(|id| (id, state.signals[&id].clone())),
                );
            }
        }
        Ok(values)
    }

    fn implicit_body(&mut self, region: &Region) -> Result<SymState> {
        let mut state = self.comb_frame(region.process)?;
        self.execute(region.body, &mut state, ExecutionContext::Combinational)?;
        Ok(state)
    }

    pub(super) fn validate_implicit_clock_edges(&self, clocks: &BTreeSet<SignalId>) -> Result<()> {
        // An implicit process that wakes on the clock itself could race a
        // clocked reader in the active region. Do not pick an execution order.
        for r in &self.implicit {
            for id in &r.reads {
                let mut cone = BTreeSet::from([*id]);
                self.driver_cone(*id, &mut cone)?;
                if !cone.is_disjoint(clocks) {
                    return Err(unsupported(
                        "@* sensitivity overlaps an explicit event source",
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn implicit_values(&mut self) -> Result<BTreeMap<SignalId, Logic>> {
        let signals: BTreeSet<_> = self
            .implicit
            .iter()
            .flat_map(|r| &r.reads)
            .copied()
            .collect();
        signals
            .into_iter()
            .map(|id| {
                Ok((
                    id,
                    self.signal(id, &SymState::default(), ExecutionContext::Combinational)?,
                ))
            })
            .collect()
    }

    /// Compare settled signal values in two frames, not just the inputs or
    /// the clock level. This pass is also used after an NBA changes a register.
    pub(super) fn run_implicit(
        &mut self,
        old: BTreeMap<SignalId, Logic>,
        storage: BTreeMap<SignalId, Logic>,
    ) -> Result<(BTreeMap<SignalId, Logic>, Vec<ProcessEvent>)> {
        if self.implicit.is_empty() {
            return Ok((storage, Vec::new()));
        }
        let previous = std::mem::replace(&mut self.before, storage);
        let cache = std::mem::take(&mut self.comb);
        let mut events = Vec::new();
        for layer in self.implicit.clone().chunk_by(|a, b| a.layer == b.layer) {
            // A port or continuous driver cached before its producer ran would
            // turn a combinational wire into a one-step delay.
            self.comb.clear();
            for r in layer {
                let mut guard = self.formula.boolean(false);
                for &id in &r.reads {
                    let now =
                        self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
                    let same = self.formula.same_value(old[&id].clone(), now);
                    let changed = self.formula.not(same);
                    guard = self.formula.or(guard, changed);
                }
                let state = self.implicit_body(r)?;
                for (&id, value) in &state.signals {
                    self.before.insert(
                        id,
                        self.formula.logic_ite(
                            guard.clone(),
                            value.clone(),
                            self.before[&id].clone(),
                        ),
                    );
                }
                events.push(ProcessEvent {
                    process: r.process,
                    timing: r.timing,
                    guard,
                    updates: state.signals,
                });
            }
        }
        let next = std::mem::replace(&mut self.before, previous);
        self.comb = cache;
        Ok((next, events))
    }
}

pub(super) fn dependency_layers(
    deps: &BTreeMap<ProcessId, BTreeSet<ProcessId>>,
    cycle: &str,
) -> Result<BTreeMap<ProcessId, usize>> {
    let mut remaining = BTreeMap::new();
    let mut consumers = BTreeMap::<_, Vec<_>>::new();
    let mut ready = Vec::new();
    for (&process, producers) in deps {
        remaining.insert(process, producers.len());
        if producers.is_empty() {
            ready.push(process);
        }
        for producer in producers {
            consumers.entry(*producer).or_default().push(process);
        }
    }
    let mut layers = BTreeMap::new();
    let mut layer = 0;
    while !ready.is_empty() {
        for producer in std::mem::take(&mut ready) {
            layers.insert(producer, layer);
            for consumer in consumers.get(&producer).into_iter().flatten() {
                let n = remaining.get_mut(consumer).unwrap();
                *n -= 1;
                if *n == 0 {
                    ready.push(*consumer);
                }
            }
        }
        layer += 1;
    }
    if layers.len() != deps.len() {
        return Err(unsupported(cycle));
    }
    Ok(layers)
}
