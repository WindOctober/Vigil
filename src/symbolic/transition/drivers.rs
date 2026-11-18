//! Resolve stored values and combinational driver cones in the current execution frame.
use super::*;

impl Builder<'_> {
    pub(super) fn signal(
        &mut self,
        id: SignalId,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        if self.sampling_defaults {
            return self
                .sample_defaults
                .get(&id)
                .cloned()
                .ok_or_else(|| unsupported("missing default sampled value"));
        }
        if context == ExecutionContext::Initial && self.latches.contains(&id) {
            return Err(unsupported(
                "initial process reads level-sensitive storage before time-zero settling",
            ));
        }
        if let Some(access) = &mut self.clocked_access {
            access.reads.insert(id);
            if !self.visiting.is_empty() {
                access.combinational_reads.insert(id);
            }
            if self.latches.contains(&id)
                && let Some(dependencies) = self.driver_dependencies.get(&id)
            {
                access.reads.extend(dependencies);
                access.combinational_reads.extend(dependencies);
            }
        }
        if let Some(v) = state.signals.get(&id) {
            if context == ExecutionContext::Combinational
                && matches!(self.drivers.get(&id), Some(Driver::Combinational(_)))
            {
                let full = self.formula.ones(v.width);
                if state.assigned.get(&id) != Some(&full) {
                    return Err(unsupported(
                        "incomplete combinational read before all packed bits are assigned",
                    ));
                }
            }
            return Ok(v.clone());
        }
        if let Some(v) = self.inputs.get(&id) {
            return Ok(v.sampled.clone());
        }
        if let Some(v) = self.net_constants.get(&id) {
            return Ok(v.clone());
        }
        if let Some(v) = self.before.get(&id)
            && !(self.settling_latches
                && matches!(self.drivers.get(&id), Some(Driver::Combinational(_))))
        {
            return Ok(v.clone());
        }
        if context == ExecutionContext::Initial {
            return Err(unsupported(
                "initial process reads combinational logic before time-zero settling",
            ));
        }
        if let Some(v) = self.comb.get(&id) {
            return Ok(v.clone());
        }
        if !self.visiting.insert(id) {
            return Err(unsupported(format!(
                "combinational cycle/read-before-write at {}",
                self.design.signal(id).name
            )));
        }
        match self
            .drivers
            .get(&id)
            .cloned()
            .ok_or_else(|| unsupported("missing signal driver"))?
        {
            Driver::Continuous(parts) => {
                let mut packed = None;
                for part in parts.iter() {
                    let v = self.pure_expr(
                        part.value,
                        &SymState::default(),
                        ExecutionContext::Combinational,
                    )?;
                    let v = self.formula.cast_logic(v, &part.ty)?;
                    packed = Some(match packed {
                        Some(high) => self.formula.logic_concat(high, v),
                        None => v,
                    });
                }
                let value = packed.ok_or_else(|| unsupported("empty continuous driver"))?;
                let value = self.formula.cast_logic(value, &self.design.signal(id).ty)?;
                self.comb.insert(id, value);
            }
            Driver::Combinational(process) => {
                let writes = self.process_writes[&process].clone();
                self.visiting.extend(&writes);
                // Missing branches and unwritten bits retain their stored value.
                // Explicit feedback reads still require an assigned value above.
                let mut local = SymState {
                    signals: writes
                        .iter()
                        .filter_map(|id| self.before.get(id).cloned().map(|value| (*id, value)))
                        .collect(),
                    ..SymState::default()
                };
                self.execute(
                    self.design.process(process).body,
                    &mut local,
                    ExecutionContext::Combinational,
                )?;
                for target in &writes {
                    let width = shape(&self.design.signal(*target).ty)?.0;
                    if local.assigned.get(target) != Some(&self.formula.ones(width)) {
                        self.latches.insert(*target);
                    }
                    let value = local
                        .signals
                        .get(target)
                        .ok_or_else(|| unsupported("incomplete combinational assignment"))?;
                    self.comb.insert(*target, value.clone());
                }
                for target in writes {
                    self.visiting.remove(&target);
                }
            }
        }
        self.visiting.remove(&id);
        Ok(self.comb[&id].clone())
    }
}
