//! Clock-indexed observation state, independent of assertion enable/disable.
use super::*;

#[derive(Clone, Debug)]
pub struct HistoryUpdate {
    pub expression: ExprId,
    pub clock: SignalId,
    pub edge: EdgeKind,
    pub before: Logic,
    pub after: Logic,
    pub sampled: Logic,
    pub initial: Logic,
    pub value: Logic,
}

impl HistoryUpdate {
    /// Allocate an observation cell. Its initial value is supplied by the
    /// consumer: SVA defaults and proof-monitor initialization are distinct.
    pub(crate) fn new(
        f: &mut Formula,
        name: &str,
        expression: ExprId,
        timing: (SignalId, EdgeKind),
        sampled: Logic,
        initial: Logic,
    ) -> Self {
        let before = f.logic_input(&format!("{name}_pre"), sampled.width, sampled.signed, true);
        let after = f.logic_input(&format!("{name}_post"), sampled.width, sampled.signed, true);
        Self {
            expression,
            clock: timing.0,
            edge: timing.1,
            value: before.clone(),
            before,
            after,
            sampled,
            initial,
        }
    }

    /// Sampling observes the source boundary; other global steps retain history.
    pub(crate) fn update(&mut self, f: &mut Formula, event: BoolTerm) -> BoolTerm {
        self.value = f.logic_ite(event, self.sampled.clone(), self.before.clone());
        f.same_value(self.after.clone(), self.value.clone())
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum SamplingFrame {
    Before,
    Execution,
    After,
}

impl Builder<'_> {
    pub(super) fn sampled_value(
        &mut self,
        id: ExprId,
        sampled: &SampledValueExpr,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let Some(frame) = self.sampling_frame else {
            return Err(unsupported(
                "sampled-value execution requires a concurrent observation context",
            ));
        };
        if self.sampling_defaults || self.sampling_operand || !state.locals.is_empty() {
            return Err(unsupported(
                "nested or local-dependent sampled-value expressions",
            ));
        }
        let SampledValueExpr::ValueChange {
            kind,
            value,
            clock: SamplingClock::Resolved(timing),
        } = sampled
        else {
            return Err(unsupported(
                "only $stable, $changed, $rose and $fell sampled history is supported",
            ));
        };
        if frame == SamplingFrame::Execution {
            // SVA observes the pre-execution sample, not changed step inputs.
            return self.sampled_results.get(&id).cloned().ok_or_else(|| {
                unsupported("sampled expression was not prepared at the source boundary")
            });
        }
        let (clock, edge) = crate::environment::clock(self.design, *timing).map_err(unsupported)?;
        if !self.inputs.contains_key(&clock) {
            return Err(unsupported(
                "sample history requires an external event source",
            ));
        }
        self.sampling_operand = true;
        let current = self.pure_expr(*value, state, context);
        self.sampling_operand = false;
        let current = current?;
        // Equivalent clock aliases share one history. Different edges do not.
        let existing = self
            .histories
            .iter()
            .position(|h| h.expression == *value && h.clock == clock && h.edge == edge);
        let index = if let Some(index) = existing {
            index
        } else {
            if frame != SamplingFrame::Before {
                return Err(unsupported(
                    "history must be allocated at the source boundary",
                ));
            }
            self.sampling_defaults = true;
            let initial = self.pure_expr(
                *value,
                &SymState::default(),
                ExecutionContext::Combinational,
            );
            self.sampling_defaults = false;
            let initial = initial?;
            let index = self.histories.len();
            // History may start X even when formal inputs are known bits.
            self.histories.push(HistoryUpdate::new(
                &mut self.formula,
                &format!("history_{index}"),
                *value,
                (clock, edge),
                current.clone(),
                initial,
            ));
            index
        };
        let previous = if frame == SamplingFrame::Before {
            self.histories[index].before.clone()
        } else {
            self.histories[index].after.clone()
        };
        let condition = match kind {
            ValueChangeKind::Stable | ValueChangeKind::Changed => {
                let equal = self.formula.same_value(current, previous);
                if *kind == ValueChangeKind::Stable {
                    equal
                } else {
                    self.formula.not(equal)
                }
            }
            ValueChangeKind::Rose | ValueChangeKind::Fell => {
                // IEEE 16.9.3: inspect only the sampled LSB. X/Z may be the
                // previous value, but the current bit must be known 1 / 0.
                let current = self.formula.logic_extract(current, 0, 0);
                let previous = self.formula.logic_extract(previous, 0, 0);
                let level =
                    self.formula
                        .logic_known(1, u64::from(*kind == ValueChangeKind::Rose), false);
                let now = self.formula.same_value(current, level.clone());
                let was = self.formula.same_value(previous, level);
                let changed = self.formula.not(was);
                self.formula.and(now, changed)
            }
        };
        let one = self.formula.logic_known(1, 1, false);
        let zero = self.formula.logic_known(1, 0, false);
        let result = self.formula.logic_ite(condition, one, zero);
        if frame == SamplingFrame::Before {
            self.sampled_results.insert(id, result.clone());
        }
        Ok(result)
    }

    pub(super) fn finish_histories(&mut self) -> Result<(BoolTerm, BoolTerm)> {
        let mut relation = self.formula.boolean(true);
        let mut initial = self.formula.boolean(true);
        for history in &mut self.histories {
            let event = event_condition(
                &mut self.formula,
                &self.inputs[&history.clock],
                history.edge,
            )?;
            self.event_inputs.insert(history.clock);
            let step = history.update(&mut self.formula, event);
            relation = self.formula.and(relation, step);
            let start = self
                .formula
                .same_value(history.before.clone(), history.initial.clone());
            initial = self.formula.and(initial, start);
        }
        Ok((relation, initial))
    }

    pub(super) fn prepare_sample_defaults(&mut self) -> Result<()> {
        for signal in self.design.signals() {
            let value = if let SignalStorage::Variable {
                initializer: Some(expr),
                ..
            } = signal.storage
            {
                let value =
                    self.pure_expr(expr, &SymState::default(), ExecutionContext::Combinational)?;
                if !self.formula.is_ground(&[value.payload(), value.special()]) {
                    return Err(unsupported(
                        "runtime declaration initialization is not supported",
                    ));
                }
                self.formula.cast_logic(value, &signal.ty)?
            } else {
                // IEEE 16.5.1: default sampled net values follow the data type,
                // not the net driver (an undriven wire samples default X, not Z).
                let (width, signed, four) = shape(&signal.ty)?;
                if four {
                    self.formula.logic_x(width, signed)
                } else {
                    self.formula.logic_known(width, 0, signed)
                }
            };
            self.sample_defaults.insert(signal.id, value);
        }
        Ok(())
    }
}
