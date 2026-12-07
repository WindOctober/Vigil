//! Settle acyclic driver cones for latches and partially driven packed variables.
use super::*;
use crate::symbolic::state::StorageId;

impl Builder<'_> {
    /// Execute once with provisional old values. An incomplete write mask means
    /// that some paths or packed bits need storage, not that the process is invalid.
    pub(super) fn classify_combinational_storage(&mut self) -> Result<()> {
        self.settling = true;
        for id in self.drivers.keys().copied().collect::<Vec<_>>() {
            self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
        }
        self.settling = false;
        self.comb.clear();
        for (&id, driver) in &self.drivers {
            if !driver.combinational.is_empty() && !self.settled_signals.contains(&id) {
                self.before.remove(&id);
                self.after.remove(&id);
                if let SignalStorage::Variable {
                    initializer: Some(_),
                    ..
                } = self.design.signal(id).storage
                {
                    return Err(unsupported(
                        "initialized combinational variable requires time-zero scheduling",
                    ));
                }
            }
        }
        // Static dependencies preserve scheduling checks even when a formula
        // folds to a constant or a latch read resolves to an intermediate value.
        for id in self.settled_signals.clone() {
            let mut dependencies = BTreeSet::new();
            self.driver_cone(id, &mut dependencies)?;
            self.driver_dependencies.insert(id, dependencies);
        }
        Ok(())
    }

    pub(super) fn driver_cone(&self, id: SignalId, seen: &mut BTreeSet<SignalId>) -> Result<()> {
        let Some(group) = self.drivers.get(&id) else {
            return Ok(());
        };
        let mut reads = BTreeSet::new();
        for part in group.continuous.iter() {
            reads.extend(self.expression_effects(part.value)?.reads);
        }
        for process in &group.combinational {
            if let Some(slice) = self.output_slices.get(&(*process, id)) {
                reads.extend(&slice.inputs);
                continue;
            }
            let locals = &self.process_writes[process];
            reads.extend(
                self.statement_effects(self.design.process(*process).body)?
                    .reads
                    .into_iter()
                    // Only drop private, fully assigned intermediates. A sibling
                    // lane or a latch written by this process is still a dependency.
                    .filter(|r| {
                        !matches!(r, StorageId::Signal(s) if locals.contains(s)
                        && !self.settled_signals.contains(s)
                        && self.drivers[s].continuous.is_empty()
                        && self.drivers[s].combinational == [*process]
                        && !self.clocked.iter().any(|(p, _, _)| self.process_writes[p].contains(s)))
                    }),
            );
        }
        for read in reads {
            if let StorageId::Signal(signal) = read
                && seen.insert(signal)
            {
                self.driver_cone(signal, seen)?;
            }
        }
        Ok(())
    }

    /// Follow a pure expression through elaborated ports and combinational drivers.
    fn observation_cone(&self, expr: ExprId) -> Result<BTreeSet<SignalId>> {
        let mut cone = BTreeSet::new();
        for read in self.expression_effects(expr)?.reads {
            let StorageId::Signal(id) = read else {
                return Err(unsupported("expression reads a non-input variable"));
            };
            if cone.insert(id) {
                self.driver_cone(id, &mut cone)?;
            }
        }
        Ok(cone)
    }

    pub(super) fn event_storage(
        &self,
        expr: ExprId,
        inputs: &mut BTreeSet<SignalId>,
    ) -> Result<BTreeSet<SignalId>> {
        let mut cone = self.observation_cone(expr)?;
        if !cone.is_disjoint(&self.rate_inputs) {
            return Err(unsupported(
                "derived event expression depends on a rate_input",
            ));
        }
        if !cone.is_disjoint(&self.settled_signals)
            || !cone.is_disjoint(&self.nba_decoders)
            || self
                .implicit
                .iter()
                .any(|r| !cone.is_disjoint(&self.process_writes[&r.process]))
        {
            return Err(unsupported(
                "event depends on combinational storage or NBA decoder; an event scheduler is required",
            ));
        }
        inputs.extend(cone.iter().filter(|id| self.inputs.contains_key(id)));
        cone.retain(|id| self.before.contains_key(id));
        Ok(cone)
    }

    /// These roots can be observed by replaying their queued NBA writes. Latch
    /// and implicit-process settling require a different event model.
    pub(super) fn cancellation_registers(&self, expr: ExprId) -> Result<BTreeSet<SignalId>> {
        let mut registers = BTreeSet::new();
        let cone = self.observation_cone(expr)?;
        let rates = cone.intersection(&self.rate_inputs).count();
        for id in cone {
            if self.nba_decoders.contains(&id) {
                return Err(unsupported(
                    "asynchronous disable through an NBA decoder requires delta-cycle scheduling",
                ));
            }
            if !self.before.contains_key(&id) {
                continue;
            }
            if self.settled_signals.contains(&id)
                || self
                    .implicit
                    .iter()
                    .any(|r| self.process_writes[&r.process].contains(&id))
            {
                return Err(unsupported(format!(
                    "disable condition observes {} during combinational settling",
                    self.design.signal(id).name
                )));
            }
            registers.insert(id);
        }
        if rates > 1
            || (rates != 0
                && self
                    .clocked
                    .iter()
                    .any(|(proc, ..)| !self.process_writes[proc].is_disjoint(&registers)))
        {
            return Err(unsupported(
                "disable condition mixes rate_input and other commit writes; intermediate cancellation is unsupported",
            ));
        }
        Ok(registers)
    }

    /// Resolve the driver DAG with this storage snapshot and current step inputs.
    /// Register lanes remain fixed; continuous lanes and transparent latches
    /// follow their drivers. Feedback requiring delta-cycle iteration is rejected.
    pub(super) fn settle_storage(
        &mut self,
        storage: BTreeMap<SignalId, Logic>,
    ) -> Result<BTreeMap<SignalId, Logic>> {
        if self.settled_signals.is_empty() {
            return Ok(storage);
        }
        let previous = std::mem::replace(&mut self.before, storage.clone());
        let cache = std::mem::take(&mut self.comb);
        self.settling = true;
        let result = (|| {
            let mut settled = storage;
            for id in self.settled_signals.clone() {
                let value =
                    self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
                settled.insert(id, value);
            }
            Ok(settled)
        })();
        self.settling = false;
        self.before = previous;
        self.comb = cache;
        result
    }

    pub(super) fn validate_latch_events(&self, dependencies: &BTreeSet<SignalId>) -> Result<()> {
        for id in &self.settled_signals {
            if !self.driver_dependencies[id].is_disjoint(dependencies) {
                return Err(unsupported(
                    "event-driven combinational storage cones require active-region scheduling",
                ));
            }
        }
        Ok(())
    }
}
