//! Clock-indexed observation state, independent of assertion enable/disable.
use super::*;

const MAX_PAST_DEPTH: i64 = 8;

#[derive(Clone, Debug)]
pub struct HistoryUpdate {
    /// Source operands with the same sample and default in this clock domain.
    pub operands: BTreeSet<ExprId>,
    pub ty: VirType,
    pub depth: u8,
    pub clock: SignalId,
    pub edge: EdgeKind,
    /// A source-boundary predicate; None counts every tick of this clock.
    pub gate: Option<BoolTerm>,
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
        depth: u8,
        timing: (SignalId, EdgeKind),
        ty: &VirType,
        sampled: Logic,
        initial: Logic,
    ) -> Result<Self> {
        let mut cell = |suffix| {
            let name = format!("{name}_{suffix}");
            if ty.is_unpacked_storage() {
                storage_input(f, &name, ty, true)
            } else {
                Ok(f.logic_input(&name, sampled.width, sampled.signed, true))
            }
        };
        let before = cell("pre")?;
        let after = cell("post")?;
        Ok(Self {
            ty: ty.clone(),
            depth,
            operands: BTreeSet::new(),
            clock: timing.0,
            edge: timing.1,
            gate: None,
            value: before.clone(),
            before,
            after,
            sampled,
            initial,
        })
    }

    /// Sampling observes the source boundary; other global steps retain history.
    pub(crate) fn update(&mut self, f: &mut Formula, event: BoolTerm) {
        let event = match &self.gate {
            Some(gate) => f.and(event, gate.clone()),
            None => event,
        };
        self.value = f.logic_ite(event, self.sampled.clone(), self.before.clone());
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
        if !state.locals.is_empty() {
            return Err(unsupported("local-dependent sampled-value expressions"));
        }
        let (value, SamplingClock::Resolved(timing), depth, gate, change) = match *sampled {
            SampledValueExpr::ValueChange { kind, value, clock } => {
                (value, clock, 1, None, Some(kind))
            }
            SampledValueExpr::Past {
                value,
                ticks,
                gate,
                clock,
            } => {
                let n = ticks
                    .map(|e| self.constant_integer(e))
                    .transpose()?
                    .unwrap_or(1);
                if !(1..=MAX_PAST_DEPTH).contains(&n) {
                    return Err(unsupported(format!(
                        "$past depth {n} outside supported range 1..={MAX_PAST_DEPTH}"
                    )));
                }
                (value, clock, n as u8, gate, None)
            }
            SampledValueExpr::Sampled { .. } => return Err(unsupported("$sampled observation")),
        };
        let ty = &self.design.expression(value).ty;
        if ty.is_unpacked_storage()
            && matches!(change, Some(ValueChangeKind::Rose | ValueChangeKind::Fell))
        {
            return Err(unsupported(
                "$rose/$fell requires a packed integral operand",
            ));
        }
        let cached = self.sampled_results.get(&id);
        if self.sampling_defaults {
            // The source-frame walk already prepared this nested observation.
            // A missing tick reads its default, never an unconstrained pre-state.
            let &(index, _) =
                cached.ok_or_else(|| unsupported("nested sample has no prepared default"))?;
            let initial = self.histories[index].initial.clone();
            return Ok(match change {
                Some(kind) => self.sample_change(ty, kind, initial.clone(), initial)?,
                None => initial,
            });
        }
        match (frame, cached) {
            (SamplingFrame::Before | SamplingFrame::Execution, Some((_, result))) => {
                return Ok(result.clone());
            }
            // A past value is entirely in the tap. Do not evaluate the operand
            // again under post-state inputs (it may be an indexed RAM read).
            (SamplingFrame::After, Some((index, _))) if change.is_none() => {
                return Ok(self.histories[*index].after.clone());
            }
            (SamplingFrame::After | SamplingFrame::Execution, None) => {
                return Err(unsupported(
                    "sampled expression was not prepared at the source boundary",
                ));
            }
            _ => {}
        }
        let (clock, edge) = crate::environment::clock(self.design, timing).map_err(unsupported)?;
        if !self.inputs.contains_key(&clock) {
            return Err(unsupported(
                "sample history requires an external event source",
            ));
        }
        let outer_operand = std::mem::replace(&mut self.sampling_operand, true);
        let current = self.pure_storage_expr(value, state, context);
        let gate = gate
            .map(|id| self.pure_expr(id, state, context))
            .transpose();
        self.sampling_operand = outer_operand;
        let current = current?;
        let gate = gate?.map(|value| self.formula.is_true(value));
        let index = if let Some(&(index, _)) = self.sampled_results.get(&id) {
            index
        } else {
            self.sampling_defaults = true;
            let initial = self.pure_storage_expr(
                value,
                &SymState::default(),
                ExecutionContext::Combinational,
            );
            self.sampling_defaults = false;
            self.history_tap(value, (clock, edge), depth, gate, current.clone(), initial?)?
        };
        let previous = if frame == SamplingFrame::Before {
            self.histories[index].before.clone()
        } else {
            self.histories[index].after.clone()
        };
        let result = if let Some(kind) = change {
            self.sample_change(ty, kind, current, previous)?
        } else {
            previous
        };
        if frame == SamplingFrame::Before {
            self.sampled_results.insert(id, (index, result.clone()));
        }
        Ok(result)
    }

    /// Extend only the missing suffix. Every stage samples the previous
    /// stage's *old* value; all stages start at the operand's default.
    fn history_tap(
        &mut self,
        operand: ExprId,
        timing: (SignalId, EdgeKind),
        depth: u8,
        gate: Option<BoolTerm>,
        mut sample: Logic,
        initial: Logic,
    ) -> Result<usize> {
        let ty = &self.design.expression(operand).ty;
        for stage in 1..=depth {
            let index = if let Some(index) = self.histories.iter().position(|h| {
                &h.ty == ty
                    && h.depth == stage
                    && (h.clock, h.edge) == timing
                    && h.gate == gate
                    && h.sampled == sample
                    && h.initial == initial
            }) {
                index
            } else {
                let index = self.histories.len();
                let mut cell = HistoryUpdate::new(
                    &mut self.formula,
                    &format!("history_{index}"),
                    stage,
                    timing,
                    ty,
                    sample.clone(),
                    initial.clone(),
                )?;
                cell.gate = gate.clone();
                self.histories.push(cell);
                index
            };
            self.histories[index].operands.insert(operand);
            if stage == depth {
                return Ok(index);
            }
            sample = self.histories[index].before.clone();
        }
        unreachable!("sample history depth is positive")
    }

    fn sample_change(
        &mut self,
        ty: &VirType,
        kind: ValueChangeKind,
        current: Logic,
        previous: Logic,
    ) -> Result<Logic> {
        let condition = match kind {
            ValueChangeKind::Stable | ValueChangeKind::Changed => {
                let equal = arrays::storage_case_equal(&mut self.formula, ty, &current, &previous)?;
                if kind == ValueChangeKind::Stable {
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
                        .logic_known(1, u64::from(kind == ValueChangeKind::Rose), false);
                let now = self.formula.same_value(current, level.clone());
                let was = self.formula.same_value(previous, level);
                let changed = self.formula.not(was);
                self.formula.and(now, changed)
            }
        };
        Ok(self.formula.logic_from_bool(condition))
    }

    pub(super) fn finish_histories(&mut self, start: usize) -> Result<(BoolTerm, BoolTerm)> {
        let mut auxiliary = crate::symbolic::auxiliary::Auxiliary::new(&mut self.formula);
        for history in &mut self.histories[start..] {
            for v in [&history.before, &history.after] {
                arrays::constrain_storage_domain(
                    &mut self.formula,
                    &history.ty,
                    v,
                    &mut auxiliary.relation,
                )?;
            }
            arrays::constrain_storage_domain(
                &mut self.formula,
                &history.ty,
                &history.before,
                &mut auxiliary.initial,
            )?;
            let input = &self.inputs[&history.clock];
            let event = event_condition(
                &mut self.formula,
                &input.before,
                &input.sampled,
                history.edge,
            )?;
            // A passive observation reads an edge. It must not promote a data
            // pin to a scheduling event and thereby constrain other RTL inputs.
            history.update(&mut self.formula, event);
            auxiliary.define_logic(
                &mut self.formula,
                &history.before,
                &history.after,
                &history.value,
                Some(&history.initial),
            );
        }
        Ok((auxiliary.relation, auxiliary.initial))
    }

    pub(super) fn prepare_sample_defaults(&mut self) -> Result<()> {
        for signal in self.design.signals() {
            let value = if let SignalStorage::Variable {
                initializer: Some(expr),
                ..
            } = signal.storage
            {
                self.check_storage_assignment(&signal.ty, expr)?;
                let value = self.pure_storage_rhs(expr)?;
                if !self.formula.is_ground(&[value.payload(), value.special()]) {
                    return Err(unsupported(
                        "runtime declaration initialization is not supported",
                    ));
                }
                arrays::cast_storage(&mut self.formula, value, &signal.ty)?
            } else {
                // IEEE 16.5.1: default sampled net values follow the data type,
                // not the net driver (an undriven wire samples default X, not Z).
                storage_default(&mut self.formula, &signal.ty)?
            };
            self.sample_defaults.insert(signal.id, value);
        }
        Ok(())
    }
}
