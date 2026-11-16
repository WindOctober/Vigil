//! Edge guards and simultaneous process updates, with scheduling hazards rejected.
use super::*;

impl Builder<'_> {
    fn event(&mut self, timing: TimingId) -> Result<BoolTerm> {
        match &self.design.timing(timing).kind {
            TimingControlKind::EventList(events) => {
                let mut result = self.formula.boolean(false);
                for event in events {
                    let event = self.event(*event)?;
                    result = self.formula.or(result, event);
                }
                Ok(result)
            }
            TimingControlKind::SignalEvent {
                edge,
                expression,
                iff: None,
            } => {
                let ExprKind::Signal(id) = self.design.expression(*expression).kind else {
                    return Err(unsupported("event source must be a direct input"));
                };
                let id = self.design.resolve_input_alias(id).ok_or_else(|| {
                    unsupported("converted or derived port clocks require an event scheduler")
                })?;
                self.event_inputs.insert(id);
                let input = self
                    .inputs
                    .get(&id)
                    .ok_or_else(|| unsupported("derived clocks require an event scheduler"))?;
                if input.sampled.width != 1
                    || !matches!(
                        edge,
                        EdgeKind::PosEdge | EdgeKind::NegEdge | EdgeKind::BothEdges
                    )
                {
                    return Err(unsupported(
                        "event source must be a scalar edge-qualified input",
                    ));
                }
                let old = input.before.clone();
                let new = input.sampled.clone();
                let zero = self.formula.logic_known(1, 0, false);
                let one = self.formula.logic_known(1, 1, false);
                let old0 = self.formula.same_value(old.clone(), zero.clone());
                let old1 = self.formula.same_value(old, one.clone());
                let new0 = self.formula.same_value(new.clone(), zero);
                let new1 = self.formula.same_value(new, one);
                let not_new0 = self.formula.not(new0.clone());
                let not_new1 = self.formula.not(new1.clone());
                let not_old0 = self.formula.not(old0.clone());
                let not_old1 = self.formula.not(old1.clone());
                let rise_a = self.formula.and(old0, not_new0);
                let rise_b = self.formula.and(not_old1, new1);
                let rise = self.formula.or(rise_a, rise_b);
                let fall_a = self.formula.and(old1, not_new1);
                let fall_b = self.formula.and(not_old0, new0);
                let fall = self.formula.or(fall_a, fall_b);
                Ok(match edge {
                    EdgeKind::PosEdge => rise,
                    EdgeKind::NegEdge => fall,
                    _ => self.formula.or(rise, fall),
                })
            }
            _ => Err(unsupported("unsupported event timing or iff qualification")),
        }
    }

    /// Execute each process from the same pre-state, then merge guarded writes.
    pub(super) fn clocked_updates(
        &mut self,
    ) -> Result<(Vec<ProcessEvent>, BTreeMap<SignalId, Logic>)> {
        let mut events = Vec::new();
        let mut next = self.before.clone();
        let mut accesses = Vec::new();
        for (process, timing, body) in self.clocked.clone() {
            let guard = self.event(timing)?;
            // Each process starts with pre-state storage. Blocking updates are
            // visible only inside that execution; NBA values remain deferred.
            let mut state = SymState {
                signals: self.process_writes[&process]
                    .iter()
                    .map(|id| (*id, self.before[id].clone()))
                    .collect(),
                ..SymState::default()
            };
            // Re-evaluate driver cones while recording reads; cached formulas
            // must not conceal cross-process or combinational scheduling hazards.
            self.comb.clear();
            self.clocked_access = Some(ClockedAccess::default());
            self.execute(body, &mut state, ExecutionContext::Clocked)?;
            accesses.push((process, self.clocked_access.take().unwrap()));
            let mut updates = state.signals;
            for (id, pending) in state.pending {
                let mut current = updates[&id].clone();
                for write in pending {
                    current = write.apply(&mut self.formula, current);
                }
                updates.insert(id, current);
            }
            for (&id, value) in &updates {
                let mut combined = next[&id].clone();
                for range in &self.process_regions[&process][&id] {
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
            events.push(ProcessEvent {
                process,
                timing,
                guard,
                updates,
            });
        }
        for (writer, access) in &accesses {
            for (reader, other) in &accesses {
                for signal in &access.blocking_writes {
                    if (writer != reader && other.reads.contains(signal))
                        || other.combinational_reads.contains(signal)
                    {
                        return Err(unsupported(format!(
                            "blocking write to {} has a cross-process or combinational read requiring event scheduling",
                            self.design.signal(*signal).name
                        )));
                    }
                }
            }
        }
        Ok((events, next))
    }
}
