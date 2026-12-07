//! Edge guards and process updates within a single global step.
use super::*;

pub(super) struct Activation {
    pub process: ProcessId,
    pub timing: TimingId,
    pub body: StatementId,
    pub guard: BoolTerm,
    pub state: SymState,
    pub access: ClockedAccess,
}

struct DerivedEdge {
    expression: ExprId,
    edge: EdgeKind,
    storage: BTreeSet<SignalId>,
}

impl Builder<'_> {
    fn event(
        &mut self,
        timing: TimingId,
        dependencies: &mut BTreeSet<SignalId>,
        derived: &mut Vec<DerivedEdge>,
    ) -> Result<BoolTerm> {
        match &self.design.timing(timing).kind {
            TimingControlKind::EventList(events) => {
                let mut result = self.formula.boolean(false);
                for event in events {
                    let event = self.event(*event, dependencies, derived)?;
                    result = self.formula.or(result, event);
                }
                Ok(result)
            }
            TimingControlKind::SignalEvent {
                edge,
                expression,
                iff: None,
            } => {
                let expr = *expression;
                if let ExprKind::Signal(id) = self.design.expression(expr).kind
                    && let Some(id) = self.design.resolve_input_alias(id)
                    && let Some(input) = self.inputs.get(&id)
                {
                    self.event_inputs.insert(id);
                    dependencies.insert(id);
                    return event_condition(
                        &mut self.formula,
                        &input.before,
                        &input.sampled,
                        *edge,
                    );
                }
                let storage = self.event_storage(expr, dependencies)?;
                if !storage.is_empty() {
                    derived.push(DerivedEdge {
                        expression: expr,
                        edge: *edge,
                        storage,
                    });
                }
                let old = self.with_previous_inputs(|b| b.edge_value(expr))?;
                let new = self.edge_value(expr)?;
                event_condition(&mut self.formula, &old, &new, *edge)
            }
            _ => Err(unsupported("unsupported event timing or iff qualification")),
        }
    }

    fn edge_value(&mut self, expr: ExprId) -> Result<Logic> {
        self.pure_expr(expr, &SymState::default(), ExecutionContext::Combinational)
    }

    pub(super) fn clocked_frame(&self, process: ProcessId) -> SymState {
        SymState {
            signals: self.process_writes[&process]
                .iter()
                .map(|id| (*id, self.before[id].clone()))
                .collect(),
            ..SymState::default()
        }
    }

    fn activate(
        &mut self,
        (process, timing, body): (ProcessId, TimingId, StatementId),
        guard: BoolTerm,
    ) -> Result<Activation> {
        let mut state = self.clocked_frame(process);
        self.comb.clear();
        self.clocked_access = Some(ClockedAccess::default());
        self.execute(body, &mut state, ExecutionContext::Clocked)?;
        Ok(Activation {
            process,
            timing,
            body,
            guard,
            state,
            access: self.clocked_access.take().unwrap(),
        })
    }

    fn commit(
        &mut self,
        activation: Activation,
        next: &mut BTreeMap<SignalId, Logic>,
        assumptions: &mut BoolTerm,
        queues: &mut Vec<Vec<commits::Commit>>,
    ) -> Result<ProcessEvent> {
        let Activation {
            process,
            timing,
            guard,
            mut state,
            access,
            ..
        } = activation;
        for (id, reached) in state.starts {
            self.assertion_starts
                .insert(id, self.formula.and(guard.clone(), reached));
        }
        if !state.constraints.is_empty() {
            let not_guard = self.formula.not(guard.clone());
            for constraint in state.constraints {
                let guarded = self.formula.or(not_guard.clone(), constraint);
                *assumptions = self.formula.and(assumptions.clone(), guarded);
            }
        }
        for id in self
            .observed_registers
            .intersection(&self.process_writes[&process])
        {
            if access.blocking_writes.contains(id) {
                return Err(unsupported(format!(
                    "disable condition observes blocking updates to {}; intermediate values are not modeled",
                    self.design.signal(*id).name
                )));
            }
        }
        if !state.observed_nbas.is_empty() {
            for commit in &mut state.observed_nbas {
                commit.guard = self.formula.and(guard.clone(), commit.guard.clone());
            }
            queues.push(state.observed_nbas);
        }
        let mut updates = state.signals;
        for (id, pending) in state.pending {
            let current =
                StorageWrite::apply_all(&mut self.formula, updates[&id].clone(), &pending);
            updates.insert(id, current);
        }
        for (&id, value) in &updates {
            let mut combined = next[&id].clone();
            for range in &self.process_regions[&process][&id] {
                if range.low == 0 && range.width == value.width {
                    combined = self
                        .formula
                        .logic_ite(guard.clone(), value.clone(), combined);
                    continue;
                }
                if matches!(self.design.signal(id).ty, VirType::FixedArray { .. }) {
                    let l = ArrayLayout::new(&self.design.signal(id).ty)?;
                    let bits = l.slice(&mut self.formula, value, *range);
                    let new = l.overlay(&mut self.formula, combined.clone(), *range, bits);
                    combined = self.formula.logic_ite(guard.clone(), new, combined);
                    continue;
                }
                let value = self.formula.logic_extract(
                    value.clone(),
                    range.low + range.width - 1,
                    range.low,
                );
                combined = packed_writes::PackedWrite {
                    low: range.low,
                    value,
                    guard: guard.clone(),
                }
                .apply(&mut self.formula, combined);
            }
            next.insert(id, combined);
        }
        Ok(ProcessEvent {
            process,
            timing,
            guard,
            updates,
        })
    }

    fn derived_depth(
        &self,
        derived: &BTreeMap<usize, Vec<DerivedEdge>>,
        acts: &[Activation],
    ) -> Result<usize> {
        if derived.is_empty() {
            return Ok(0);
        }
        let mut deps: BTreeMap<_, BTreeSet<_>> =
            acts.iter().map(|a| (a.process, BTreeSet::new())).collect();
        let mut sources = BTreeSet::new();
        for (&i, edges) in derived {
            let storage: BTreeSet<_> = edges.iter().flat_map(|e| &e.storage).copied().collect();
            deps.get_mut(&acts[i].process).unwrap().extend(
                acts.iter()
                    .filter(|a| !storage.is_disjoint(&self.process_writes[&a.process]))
                    .map(|a| a.process),
            );
            sources.extend(storage);
        }
        let layers = implicit::dependency_layers(
            &deps,
            "cyclic derived event edge requires an event scheduler",
        )?;
        for a in acts {
            if !sources.is_disjoint(&a.access.blocking_writes)
                || a.state
                    .pending
                    .iter()
                    .any(|(id, writes)| sources.contains(id) && writes.len() > 1)
            {
                return Err(unsupported(
                    "derived event source has blocking or intermediate NBA writes",
                ));
            }
        }
        Ok(layers.into_values().max().unwrap_or(0))
    }

    fn validate_delta(
        &self,
        a: &Activation,
        written: &BTreeSet<SignalId>,
        unsettled: &BTreeSet<SignalId>,
    ) -> Result<()> {
        let writes = &self.process_writes[&a.process];
        let reads = &a.access.reads;
        if !a.state.starts.is_empty() {
            return Err(unsupported("procedural assertion in derived-edge process"));
        }
        if !self.observed_registers.is_disjoint(writes) {
            return Err(unsupported(
                "disable condition observes derived-edge storage across delta cycles",
            ));
        }
        // Latches and @* still settle only at the two outer boundaries.
        if !reads.is_disjoint(unsettled)
            || !writes.is_disjoint(&self.implicit_reads)
            || self
                .driver_dependencies
                .values()
                .any(|deps| !writes.is_disjoint(deps))
        {
            return Err(unsupported(
                "derived-edge process interacts with intermediate combinational storage",
            ));
        }
        // A delta-zero ordered reader uses the producer's global after-word.
        if !a.access.blocking_writes.is_empty()
            && self.racing_processes.iter().any(|p| p.process == a.process)
        {
            return Err(unsupported("blocking race in derived-edge delta round"));
        }
        for &id in reads.intersection(&self.nba_decoders) {
            let mut cone = BTreeSet::new();
            self.driver_cone(id, &mut cone)?;
            if !written.is_disjoint(&cone) {
                return Err(unsupported(
                    "derived-edge process reads a still-pending NBA decoder",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn clocked_updates(
        &mut self,
        queues: &mut Vec<Vec<commits::Commit>>,
    ) -> Result<(Vec<ProcessEvent>, BTreeMap<SignalId, Logic>, BoolTerm)> {
        let mut next = self.before.clone();
        let mut assumptions = self.formula.boolean(true);
        let mut dependencies = BTreeSet::new();
        let mut activations = Vec::new();
        let mut derived = BTreeMap::new();
        for (i, p) in self.clocked.clone().into_iter().enumerate() {
            let mut edges = Vec::new();
            let guard = self.event(p.1, &mut dependencies, &mut edges)?;
            if !edges.is_empty() {
                derived.insert(i, edges);
            }
            activations.push(self.activate(p, guard)?);
        }
        self.validate_latch_events(&dependencies)?;
        self.validate_implicit_clock_edges(&dependencies)?;
        let max_depth = self.derived_depth(&derived, &activations)?;
        self.schedule_blocking_reads(&mut activations)?;
        let mut events = activations
            .into_iter()
            .map(|a| self.commit(a, &mut next, &mut assumptions, queues))
            .collect::<Result<Vec<_>>>()?;
        if max_depth == 0 {
            return Ok((events, next, assumptions));
        }

        // Derived-edge bodies execute after the first commit.
        self.active_region = false;
        let original = self.before.clone();
        for id in &self.nba_decoders {
            self.before.remove(id);
            next.remove(id);
        }
        let disabled = self.formula.boolean(false);
        let mut written: BTreeSet<_> = events
            .iter()
            .filter(|e| e.guard != disabled)
            .flat_map(|e| &self.process_writes[&e.process])
            .copied()
            .collect();
        written.extend(&self.rate_inputs);
        let mut unsettled: BTreeSet<_> = self
            .driver_dependencies
            .iter()
            .filter_map(|(&q, deps)| (!written.is_disjoint(deps)).then_some(q))
            .collect();
        if !written.is_disjoint(&self.implicit_reads) {
            unsettled.extend(
                self.implicit
                    .iter()
                    .flat_map(|r| &self.process_writes[&r.process]),
            );
        }
        for _ in 1..=max_depth {
            if written.is_empty() {
                break;
            }
            // self.before is the execution frame for every body in this round;
            // only edge comparisons visit prev, and commits only modify next.
            let mut prev = std::mem::replace(&mut self.before, next);
            next = self.before.clone();
            let mut round = Vec::new();
            for (&i, edges) in &derived {
                let mut guard = None;
                for e in edges.iter().filter(|e| !e.storage.is_disjoint(&written)) {
                    std::mem::swap(&mut self.before, &mut prev);
                    self.comb.clear();
                    let old = self.edge_value(e.expression)?;
                    std::mem::swap(&mut self.before, &mut prev);
                    self.comb.clear();
                    let new = self.edge_value(e.expression)?;
                    let hit = event_condition(&mut self.formula, &old, &new, e.edge)?;
                    guard = Some(match guard {
                        Some(old) => self.formula.or(old, hit),
                        None => hit,
                    });
                }
                if let Some(guard) = guard {
                    let a = self.activate(self.clocked[i], guard)?;
                    self.validate_delta(&a, &written, &unsettled)?;
                    round.push((i, a));
                }
            }
            for (i, a) in &round {
                let writes = &a.access.blocking_writes;
                if !a.access.combinational_read_after_write.is_empty()
                    || (!writes.is_empty()
                        && round
                            .iter()
                            .any(|(j, b)| i != j && !writes.is_disjoint(&b.access.reads)))
                {
                    return Err(unsupported("blocking race in derived-edge delta round"));
                }
            }
            written.clear();
            for (i, a) in round {
                if a.guard != disabled {
                    written.extend(&self.process_writes[&a.process]);
                }
                let delta = self.commit(a, &mut next, &mut assumptions, queues)?;
                let event = &mut events[i];
                for (id, value) in delta.updates {
                    let old = event.updates.get_mut(&id).unwrap();
                    *old = self
                        .formula
                        .logic_ite(delta.guard.clone(), value, old.clone());
                }
                event.guard = self.formula.or(event.guard.clone(), delta.guard);
            }
        }
        self.before = original;
        self.comb.clear();
        Ok((events, next, assumptions))
    }
}
