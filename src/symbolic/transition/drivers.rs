//! Resolve stored values and combinational driver cones in the current execution frame.
use super::*;
use packed_writes::BitRange;

pub(super) struct ActiveRange {
    span: BitRange,
    requested: Option<BitRange>,
}

impl Builder<'_> {
    fn fully_assigned(&mut self, id: SignalId, state: &SymState) -> Result<bool> {
        let Some(mask) = state.assigned.get(&id) else {
            return Ok(false);
        };
        let ty = &self.design.signal(id).ty;
        if matches!(ty, VirType::FixedArray { .. }) {
            use crate::symbolic::formula::Node;
            let l = ArrayLayout::new(ty)?;
            let ones = self.formula.ones(l.elem_width);
            fn array_mask_full(mask: &Term, ones: &Term, count: usize) -> bool {
                let mut pending = vec![mask];
                let mut seen = std::collections::HashSet::new();
                while let Some(root) = pending.pop() {
                    if !seen.insert(root) {
                        continue;
                    }
                    if let Node::App(op, args) = root.node()
                        && op == "ite"
                    {
                        pending.push(&args[1]);
                        pending.push(&args[2]);
                        continue;
                    }
                    let mut keys = std::collections::HashSet::new();
                    let mut base = root;
                    // Only count actual static writes; never scan all addresses of a RAM.
                    while let Node::App(op, args) = base.node() {
                        if op != "store" || !matches!(args[1].node(), Node::Bits(_)) {
                            break;
                        }
                        if keys.insert(&args[1]) && args[2] != *ones {
                            return false;
                        }
                        base = &args[0];
                    }
                    if !(keys.len() == count
                        || matches!(base.node(), Node::ConstArray(bits) if !bits.contains('0')))
                    {
                        return false;
                    }
                }
                true
            }
            return Ok(array_mask_full(mask, &ones, l.count() as usize));
        }
        Ok(*mask == self.formula.ones(storage_shape(ty)?.0))
    }

    fn has_visiting(&self) -> bool {
        !self.visiting.is_empty()
    }

    fn check_visiting(&mut self, id: SignalId, span: BitRange) -> Result<()> {
        if let Some(active) = self
            .visiting
            .get_mut(&id)
            .and_then(|rs| rs.iter_mut().find(|r| r.span.overlaps(span)))
        {
            if active.span != span && active.span.intersection(span) == Some(span) {
                active.requested = Some(span);
            }
            let signal = self.design.signal(id);
            let suffix = if span.low == 0 && span.width == storage_shape(&signal.ty)?.0 {
                String::new()
            } else {
                format!("[{}:{}]", span.low + span.width - 1, span.low)
            };
            return Err(unsupported(format!(
                "combinational cycle/read-before-write at {}{suffix}",
                signal.name
            )));
        }
        Ok(())
    }

    fn enter_visiting(&mut self, id: SignalId, spans: &[BitRange]) -> Result<()> {
        for &span in spans {
            self.check_visiting(id, span)?;
        }
        self.visiting
            .entry(id)
            .or_default()
            .extend(spans.iter().map(|&span| ActiveRange {
                span,
                requested: None,
            }));
        Ok(())
    }

    fn leave_visiting(&mut self, id: SignalId, spans: &[BitRange]) -> Option<BitRange> {
        let active = self.visiting.get_mut(&id).unwrap();
        let start = active.len() - spans.len();
        debug_assert!(
            active[start..]
                .iter()
                .zip(spans)
                .all(|(entry, &span)| entry.span == span)
        );
        let requested = active.drain(start..).find_map(|r| r.requested);
        if active.is_empty() {
            self.visiting.remove(&id);
        }
        requested
    }

    fn with_visiting<T>(
        &mut self,
        id: SignalId,
        spans: &[BitRange],
        mut f: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        loop {
            self.enter_visiting(id, spans)?;
            let result = f(self);
            let requested = self.leave_visiting(id, spans);
            // Resolve a narrower dependency independently, never from a provisional word.
            if result.is_err()
                && let Some(part) = requested
                && !self.comb.parts.contains_key(&(id, part))
            {
                self.signal_bits(
                    id,
                    part,
                    &SymState::default(),
                    ExecutionContext::Combinational,
                )?;
            } else {
                return result;
            }
        }
    }

    pub(super) fn resolved_part(
        &mut self,
        id: SignalId,
        span: BitRange,
        evaluate: impl FnMut(&mut Self) -> Result<Logic>,
    ) -> Result<Logic> {
        if let Some(bits) = self.comb.parts.get(&(id, span)) {
            return Ok(bits.clone());
        }
        let bits = self.with_visiting(id, &[span], evaluate)?;
        self.comb.parts.insert((id, span), bits.clone());
        Ok(bits)
    }

    pub(super) fn record_signal_read(
        &mut self,
        id: SignalId,
        state: &SymState,
        context: ExecutionContext,
    ) {
        let visiting = self.has_visiting();
        if let Some(access) = &mut self.clocked_access {
            access.reads.insert(id);
            if context == ExecutionContext::Clocked
                && !access.blocking_writes.is_empty()
                && self.drivers.contains_key(&id)
            {
                let prior = state
                    .assigned
                    .iter()
                    .filter_map(|(&q, mask)| {
                        (access.blocking_writes.contains(&q)
                            && *mask
                                != assigned_constant(
                                    &mut self.formula,
                                    &self.design.signal(q).ty,
                                    false,
                                )
                                .expect("allocated storage"))
                        .then_some(q)
                    })
                    .collect();
                if access.cone_prior_writes != prior {
                    // A cached decode would conceal reads after a blocking write.
                    self.comb.clear();
                    access.cone_prior_writes = prior;
                }
            }
            if visiting && access.cone_prior_writes.contains(&id) {
                access.combinational_read_after_write.insert(id);
            }
            if let Some(dependencies) = self.driver_dependencies.get(&id) {
                access.reads.extend(dependencies);
                access
                    .combinational_read_after_write
                    .extend(dependencies.intersection(&access.cone_prior_writes));
            }
        }
    }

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
        if context == ExecutionContext::Initial && self.settled_signals.contains(&id) {
            return Err(unsupported(
                "initial process reads combinationally driven storage before time-zero settling",
            ));
        }
        self.record_signal_read(id, state, context);
        if let Some(v) = state.signals.get(&id) {
            if context == ExecutionContext::Combinational
                && self
                    .drivers
                    .get(&id)
                    .is_some_and(|g| !g.combinational.is_empty())
            {
                if !self.fully_assigned(id, state)? {
                    if matches!(self.design.signal(id).ty, VirType::FixedArray { .. }) {
                        return Err(unsupported("incomplete combinational read of array"));
                    }
                    let bits = self.signal_bits(
                        id,
                        packed_writes::BitRange {
                            low: 0,
                            width: v.width,
                        },
                        state,
                        context,
                    )?;
                    return Ok(Logic {
                        signed: v.signed,
                        ..bits
                    });
                }
            }
            return Ok(v.clone());
        }
        if let Some(v) = self.inputs.get(&id) {
            return Ok(if self.active_region && self.rate_inputs.contains(&id) {
                v.before.clone()
            } else {
                v.sampled.clone()
            });
        }
        if let Some(v) = self.net_constants.get(&id) {
            return Ok(v.clone());
        }
        if let Some(v) = self.before.get(&id)
            && !(self.settling && self.drivers.contains_key(&id))
        {
            return Ok(v.clone());
        }
        if context == ExecutionContext::Initial {
            return Err(unsupported(
                "initial process reads combinational logic before time-zero settling",
            ));
        }
        let (width, _, _) = storage_shape(&self.design.signal(id).ty)?;
        let full = BitRange { low: 0, width };
        self.check_visiting(id, full)?;
        if let Some(v) = self.comb.signals.get(&id) {
            return Ok(v.clone());
        }
        let group = self
            .drivers
            .get(&id)
            .cloned()
            .ok_or_else(|| unsupported("missing signal driver"))?;
        if group.continuous.is_empty()
            && let [process] = group.combinational.as_slice()
        {
            self.with_visiting(id, &[full], |b| b.eval_comb_process(*process, id))?;
            return Ok(self.comb.signals[&id].clone());
        }
        let mut word =
            if group.continuous.is_empty() {
                self.before.get(&id).cloned().map(Ok).unwrap_or_else(|| {
                    storage_default(&mut self.formula, &self.design.signal(id).ty)
                })?
            } else {
                self.continuous_value(id, &group.continuous)?
            };
        if !group.combinational.is_empty() {
            if matches!(self.design.signal(id).ty, VirType::FixedArray { .. }) {
                let l = ArrayLayout::new(&self.design.signal(id).ty)?;
                for process in group.combinational {
                    let spans = self.process_regions[&process][&id].clone();
                    let local =
                        self.with_visiting(id, &spans, |b| b.eval_comb_process(process, id))?;
                    for span in spans {
                        let part = l.slice(&mut self.formula, &local.signals[&id], span);
                        self.comb.parts.insert((id, span), part.clone());
                        word = l.overlay(&mut self.formula, word, span, part);
                    }
                }
                self.settled_signals.insert(id);
                self.comb.signals.insert(id, word.clone());
                return Ok(word);
            }
            let mut mask = vec![b'0'; width as usize];
            for part in group.continuous.iter() {
                let end = part.dest.low + part.dest.width;
                mask[(width - end) as usize..(width - part.dest.low) as usize].fill(b'1');
            }
            let mut assigned = self
                .formula
                .binary_literal(String::from_utf8(mask).unwrap());
            for process in group.combinational {
                // Each process sees its own blocking writes, never a partially
                // assembled sibling result. Only its owned lanes are published.
                let spans = self.process_regions[&process][&id].clone();
                let local = self.with_visiting(id, &spans, |b| b.eval_comb_process(process, id))?;
                if let Some(mask) = local.assigned.get(&id) {
                    assigned = self.formula.bv("bvor", assigned, mask.clone());
                }
                for span in spans {
                    let part = self.formula.logic_extract(
                        local.signals[&id].clone(),
                        span.low + span.width - 1,
                        span.low,
                    );
                    self.comb.parts.insert((id, span), part.clone());
                    word = packed_writes::PackedWrite {
                        low: span.low,
                        value: part,
                        guard: self.formula.boolean(true),
                    }
                    .apply(&mut self.formula, word);
                }
            }
            if assigned != self.formula.ones(width) {
                self.settled_signals.insert(id);
            }
        }
        self.comb.signals.insert(id, word.clone());
        Ok(word)
    }

    pub(super) fn comb_frame(&mut self, process: ProcessId) -> Result<SymState> {
        let mut state = SymState::default();
        for &id in &self.process_writes[&process] {
            state.signals.insert(
                id,
                self.before.get(&id).cloned().map(Ok).unwrap_or_else(|| {
                    storage_default(&mut self.formula, &self.design.signal(id).ty)
                })?,
            );
        }
        Ok(state)
    }

    /// Only publish complete outputs from exclusive writers. Shared outputs
    /// must go through span assembly to preserve their other drivers.
    fn eval_comb_process(&mut self, process: ProcessId, output: SignalId) -> Result<SymState> {
        let mut state = self.comb_frame(process)?;
        let key = (process, output);
        let outer_skip = std::mem::take(&mut self.part_skip);
        let outer = self.comb_output.replace(key);
        let result = self.execute(
            self.design.process(process).body,
            &mut state,
            ExecutionContext::Combinational,
        );
        self.comb_output = outer;
        self.part_skip = outer_skip;
        result?;
        for (&id, value) in &state.signals {
            if id != output && self.output_slices.contains_key(&key) {
                continue; // A sliced frame has no final value for its siblings.
            }
            let group = &self.drivers[&id];
            if group.continuous.is_empty() && group.combinational == [process] {
                if !self.fully_assigned(id, &state)? {
                    self.settled_signals.insert(id);
                }
                self.comb.signals.insert(id, value.clone());
            }
        }
        Ok(state)
    }

    pub(super) fn continuous_piece_slice(
        &mut self,
        part: &ContinuousPiece,
        hit: BitRange,
    ) -> Result<Logic> {
        debug_assert_eq!(part.dest.intersection(hit), Some(hit));
        let offset = hit.low - part.dest.low;
        let source = BitRange {
            low: part.source_low + offset,
            width: hit.width,
        };
        let width = storage_shape(&self.design.expression(part.value).ty)?.0;
        if !part
            .shared_rhs
            .is_some_and(|id| self.comb.split_rhs.contains_key(&id))
            && width == storage_shape(&part.assignment_ty)?.0
            && source.low + hit.width <= width
            && self.expression_effects(part.value)?.writes.is_empty()
        {
            let bits = self.read_bits(
                part.value,
                source,
                &mut SymState::default(),
                ExecutionContext::Combinational,
            )?;
            let bits = arrays::cast_slice(&mut self.formula, bits, &part.assignment_ty, source)?;
            return self.piece_bits(bits, part.four_state);
        }
        let value = self.continuous_piece_value(part)?;
        Ok(self
            .formula
            .logic_extract(value, offset + hit.width - 1, offset))
    }

    /// Size the shared RHS for the *whole* assignment before splitting lanes.
    /// A two-state destination converts only its own slice, not its neighbors.
    fn continuous_piece_value(&mut self, part: &ContinuousPiece) -> Result<Logic> {
        let rhs = if let Some(rhs) = part.shared_rhs.and_then(|id| self.comb.split_rhs.get(&id)) {
            rhs.clone()
        } else {
            let value = self.pure_storage_rhs(part.value)?;
            let rhs = arrays::cast_storage(&mut self.formula, value, &part.assignment_ty)?;
            if let Some(id) = part.shared_rhs {
                self.comb.split_rhs.insert(id, rhs.clone());
            }
            rhs
        };
        let width = part.dest.width;
        let bits = storage_bits(
            &mut self.formula,
            &part.assignment_ty,
            rhs,
            BitRange {
                low: part.source_low,
                width,
            },
        )?;
        self.piece_bits(bits, part.four_state)
    }

    fn piece_bits(&mut self, bits: Logic, four_state: bool) -> Result<Logic> {
        let width = bits.width;
        if four_state {
            Ok(bits)
        } else {
            self.formula.cast_logic(
                bits,
                &VirType::Integral {
                    width: BitWidth(width),
                    signed: false,
                    four_state: false,
                },
            )
        }
    }

    /// Assemble the word in declared bit order. Gaps read stored variable bits
    /// or undriven ordinary net bits (Z); they are never new independent inputs.
    fn continuous_value(&mut self, id: SignalId, parts: &[ContinuousPiece]) -> Result<Logic> {
        let ty = &self.design.signal(id).ty;
        let (width, _, _) = storage_shape(ty)?;
        if matches!(ty, VirType::FixedArray { .. }) {
            if let [p] = parts
                && matches!(*p.assignment_ty, VirType::FixedArray { .. })
                && p.dest.width == width
            {
                return self.with_visiting(id, &[p.dest], |b| b.pure_storage_rhs(p.value));
            }
            let l = ArrayLayout::new(ty)?;
            let mut result = self
                .before
                .get(&id)
                .cloned()
                .unwrap_or_else(|| l.default(&mut self.formula, true));
            for p in parts {
                let bits =
                    self.resolved_part(id, p.dest, |b| b.continuous_piece_slice(p, p.dest))?;
                result = l.overlay(&mut self.formula, result, p.dest, bits);
            }
            return Ok(result);
        }
        let mut cursor = width;
        let mut chunks = Vec::new();
        let stored = self.before.get(&id).cloned();
        let gap = |f: &mut Formula, high: u32, low: u32| match &stored {
            Some(word) => f.logic_extract(word.clone(), high - 1, low),
            None => f.logic_z(high - low, false),
        };
        for part in parts {
            let high = part.dest.low + part.dest.width;
            if cursor > high {
                chunks.push(gap(&mut self.formula, cursor, high));
            }
            chunks.push(
                self.resolved_part(id, part.dest, |b| b.continuous_piece_slice(part, part.dest))?,
            );
            cursor = part.dest.low;
        }
        if cursor != 0 {
            chunks.push(gap(&mut self.formula, cursor, 0));
        }
        let word = chunks
            .into_iter()
            .reduce(|a, b| self.formula.logic_concat(a, b))
            .ok_or_else(|| unsupported("empty continuous driver"))?;
        arrays::cast_storage(&mut self.formula, word, ty)
    }
}
