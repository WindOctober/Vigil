//! Acyclic, level-sensitive storage in the settled-input execution model.
use super::*;
use crate::symbolic::state::StorageId;

impl Builder<'_> {
    /// Execute once with provisional old values. An incomplete write mask means
    /// that some paths or packed bits need storage, not that the process is invalid.
    pub(super) fn classify_combinational_storage(&mut self) -> Result<()> {
        self.settling_latches = true;
        for id in self.drivers.keys().copied().collect::<Vec<_>>() {
            self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
        }
        self.settling_latches = false;
        self.comb.clear();
        for (&id, driver) in &self.drivers {
            if matches!(driver, Driver::Combinational(_)) && !self.latches.contains(&id) {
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
        for id in self.latches.clone() {
            let mut dependencies = BTreeSet::new();
            self.driver_cone(id, &mut dependencies)?;
            self.driver_dependencies.insert(id, dependencies);
        }
        Ok(())
    }

    fn driver_cone(&self, id: SignalId, seen: &mut BTreeSet<SignalId>) -> Result<()> {
        let (effects, locals) = match self.drivers.get(&id) {
            Some(Driver::Continuous(parts)) => {
                let mut effects = effects::Effects::default();
                for p in parts.iter() {
                    effects
                        .reads
                        .extend(self.expression_effects(p.value)?.reads);
                }
                (effects, None)
            }
            Some(Driver::Combinational(process)) => (
                self.statement_effects(self.design.process(*process).body)?,
                Some(&self.process_writes[process]),
            ),
            None => return Ok(()),
        };
        for read in effects.reads {
            if let StorageId::Signal(signal) = read
                && !locals.is_some_and(|locals| locals.contains(&signal))
                && seen.insert(signal)
            {
                self.driver_cone(signal, seen)?;
            }
        }
        Ok(())
    }

    /// Resolve the driver DAG with this storage snapshot and current step inputs.
    /// Registers remain fixed; transparent latches update, closed latches retain
    /// their snapshot values. Feedback requiring delta-cycle iteration is rejected.
    pub(super) fn settle_latches(
        &mut self,
        storage: BTreeMap<SignalId, Logic>,
    ) -> Result<BTreeMap<SignalId, Logic>> {
        if self.latches.is_empty() {
            return Ok(storage);
        }
        let previous = std::mem::replace(&mut self.before, storage.clone());
        let cache = std::mem::take(&mut self.comb);
        self.settling_latches = true;
        let result = (|| {
            let mut settled = storage;
            for id in self.latches.clone() {
                let value =
                    self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
                settled.insert(id, value);
            }
            Ok(settled)
        })();
        self.settling_latches = false;
        self.before = previous;
        self.comb = cache;
        result
    }

    pub(super) fn validate_latch_events(&self) -> Result<()> {
        for id in &self.latches {
            if !self.driver_dependencies[id].is_disjoint(&self.event_inputs) {
                return Err(unsupported(
                    "event-driven latch cones require active-region scheduling",
                ));
            }
        }
        Ok(())
    }
}
