//! Reads of static storage views request the final value of just those lanes.
//! A process-local blocking read sees its current frame; another driver must
//! never observe a provisional value that a later statement can overwrite.
use super::*;
use crate::symbolic::formula::Node;
use packed_writes::{BitRange, PackedSelection, PackedWrite};

/// low(i) is affine: low(0) accounts for the declared right bound and
/// indexed direction, and each index step moves by +/- one element stride.
fn shifted_window(
    f: &mut Formula,
    layout: &PackedSelection,
    addr: Logic,
    word: Logic,
    span: BitRange,
) -> Result<Logic> {
    use crate::solver::MAX_BIT_WIDTH;
    let r = span.width;
    let padded_w = r
        .checked_mul(2)
        .and_then(|pad| word.width.checked_add(pad))
        .filter(|&w| w <= MAX_BIT_WIDTH)
        .ok_or_else(|| unsupported("padded part select exceeds solver bit width"))?;
    // A full-width unsigned address needs a sign bit, and its product can
    // grow by ceil(log2(stride)). Leave another bit for the signed bias.
    let calc_w = addr
        .width
        .saturating_add(layout.stride.next_power_of_two().ilog2())
        .max(64)
        .saturating_add(2);
    if calc_w > MAX_BIT_WIDTH {
        return Err(unsupported("part select offset exceeds solver bit width"));
    }
    let known = f.is_known(addr.clone());
    let mut delta = f.resize(addr.payload, calc_w, addr.signed);
    if layout.stride != 1 {
        let stride = f.bits(calc_w, u64::from(layout.stride));
        delta = f.bv("bvmul", delta, stride);
    }
    let bias = i64::try_from(layout.low(0) + i128::from(span.low))
        .map_err(|_| unsupported("part select offset overflow"))?;
    let bias = f.bits(64, bias as u64);
    let bias = f.resize(bias, calc_w, true);
    let low = f.bv(
        if layout.range.left >= layout.range.right {
            "bvadd"
        } else {
            "bvsub"
        },
        bias,
        delta,
    );
    let neg_r = f.bits(64, (-i64::from(r)) as u64);
    let neg_r = f.resize(neg_r, calc_w, true);
    let n = f.bits(calc_w, u64::from(word.width));
    let above = f.bv_compare("bvsgt", low.clone(), neg_r);
    let below = f.bv_compare("bvslt", low.clone(), n);
    let overlap = f.and(above, below);
    let valid = f.and(known, overlap);
    let pad = f.logic_x(r, false);
    let padded = f.logic_concat(pad.clone(), word);
    let padded = f.logic_concat(padded, pad.clone());
    let r_bits = f.bits(calc_w, u64::from(r));
    let shift = f.bv("bvadd", low, r_bits);
    let shift = f.resize(shift, padded_w, false);
    let payload = f.bv("bvlshr", padded.payload, shift.clone());
    let special = f.bv("bvlshr", padded.special, shift);
    let bits = Logic {
        payload: f.extract(payload, r - 1, 0),
        special: f.extract(special, r - 1, 0),
        width: r,
        signed: false,
    };
    Ok(f.logic_ite(valid, bits, pad))
}

/// A blocking write accumulates lanes with OR; merging control flow selects
/// one of two masks. Only their intersection is known written on both paths.
fn definitely_written(f: &mut Formula, mask: &Term, span: BitRange) -> bool {
    use std::collections::HashMap;
    fn project(
        f: &mut Formula,
        mask: &Term,
        span: BitRange,
        memo: &mut HashMap<Term, Term>,
    ) -> Term {
        if let Some(bits) = memo.get(mask) {
            return bits.clone();
        }
        let bits = match mask.node() {
            Node::Bits(_) => f.extract(mask.clone(), span.low + span.width - 1, span.low),
            Node::App(op, args) if op == "ite" || op == "bvor" => {
                let operands = &args[args.len() - 2..];
                let a = project(f, &operands[0], span, memo);
                let b = project(f, &operands[1], span, memo);
                f.bv(if op == "ite" { "bvand" } else { "bvor" }, a, b)
            }
            _ => f.bits(span.width, 0),
        };
        memo.insert(mask.clone(), bits.clone());
        bits
    }
    if let Node::Bits(digits) = mask.node() {
        let end = digits.len() - span.low as usize;
        return !digits[end - span.width as usize..end].contains('0');
    }
    project(f, mask, span, &mut HashMap::new()) == f.ones(span.width)
}

impl Builder<'_> {
    fn range_bits(
        &mut self,
        id: ExprId,
        value: ExprId,
        selection: &RangeSelection,
        span: BitRange,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        self.unordered_operands(&[value, selection.left, selection.right])?;
        let ty = &self.design.expression(value).ty;
        let layout = self.packed_selection(ty, selection, Some(state))?;
        let width = i128::from(shape(ty)?.0);
        let result_ty = &self.design.expression(id).ty;
        let index = match &layout.start {
            Ok(i) => Some(*i),
            Err(error) => {
                // Do not reinterpret an invalid elaboration constant as a runtime address.
                let effects = self.expression_effects(selection.left)?;
                if effects.reads.is_empty()
                    && effects.writes.is_empty()
                    && !effects.nondeterministic
                    && !effects.rtl_call
                {
                    return Err(error.clone());
                }
                let address = self.eval_expr(selection.left, state, context)?;
                match arrays::ElementIndex::evaluated(&address) {
                    arrays::ElementIndex::Fixed(i) => i,
                    arrays::ElementIndex::Symbolic => {
                        let word = self.eval_expr(value, state, context)?;
                        let bits = shifted_window(&mut self.formula, &layout, address, word, span)?;
                        return arrays::cast_slice(&mut self.formula, bits, result_ty, span);
                    }
                }
            }
        };
        if let Some(i) = index {
            let low = layout.low(i);
            if selection.kind == RangeSelectionKind::Simple
                && (low < 0 || low + i128::from(shape(result_ty)?.0) > width)
            {
                return Err(unsupported("out-of-bounds part select"));
            }
            let low = low + i128::from(span.low);
            let start = low.max(0);
            let end = (low + i128::from(span.width)).min(width);
            if start < end {
                let hit = BitRange {
                    low: start as u32,
                    width: (end - start) as u32,
                };
                let bits = if hit.width == span.width || self.projectable(value)? {
                    self.read_bits(value, hit, state, context)?
                } else {
                    let word = self.eval_expr(value, state, context)?;
                    self.formula.logic_extract(word, end as u32 - 1, hit.low)
                };
                if hit.width == span.width {
                    return arrays::cast_slice(&mut self.formula, bits, result_ty, span);
                }
                let pad = self.formula.logic_x(span.width, false);
                let result = PackedWrite {
                    low: (start - low) as u32,
                    value: bits,
                    guard: self.formula.boolean(true),
                }
                .apply(&mut self.formula, pad);
                return arrays::cast_slice(&mut self.formula, result, result_ty, span);
            }
        }
        // Even a wholly invalid window must execute an effectful base once.
        if !self.projectable(value)? {
            self.eval_expr(value, state, context)?;
        }
        let result = self.formula.logic_x(span.width, false);
        arrays::cast_slice(&mut self.formula, result, result_ty, span)
    }

    /// Compose storage views before evaluating their base.
    pub(super) fn read_bits(
        &mut self,
        id: ExprId,
        span: BitRange,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let expr = self.design.expression(id);
        let (width, _, _) = storage_shape(&expr.ty)?;
        if span
            .low
            .checked_add(span.width)
            .is_none_or(|end| end > width)
        {
            return Err(unsupported("read exceeds storage bounds"));
        }
        let view = match expr.kind {
            ExprKind::Signal(signal) => {
                if span.width == width
                    && !matches!(expr.ty, VirType::FixedArray { .. })
                    && !state.signals.contains_key(&signal)
                {
                    let word = self.signal(signal, state, context)?;
                    return Ok(self.formula.logic_extract(word, width - 1, 0));
                }
                return self.signal_bits(signal, span, state, context);
            }
            ExprKind::Cast {
                kind:
                    ConversionKind::Signing
                    | ConversionKind::Implicit
                    | ConversionKind::Explicit
                    | ConversionKind::Propagated,
                value,
                ..
            } if !expr.ty.is_unpacked_storage()
                && !self.design.expression(value).ty.is_unpacked_storage()
                && storage_shape(&self.design.expression(value).ty)?.0 == width =>
            {
                let bits = self.read_bits(value, span, state, context)?;
                return arrays::cast_slice(&mut self.formula, bits, &expr.ty, span);
            }
            ExprKind::Concat(ref parts)
                if !expr.ty.is_unpacked_storage() && self.projectable(id)? =>
            {
                return self.sequence_bits(parts, None, width, span, state, context);
            }
            ExprKind::AssignmentPattern(ref parts) | ExprKind::ArrayConstant(ref parts)
                if self.projectable(id)? =>
            {
                return self.sequence_bits(parts, Some(&expr.ty), width, span, state, context);
            }
            ExprKind::Member { value, field } => self
                .design
                .expression(value)
                .ty
                .record_field(field)
                .map(|f| (value, f.offset)),
            ExprKind::RangeSelect {
                value,
                ref selection,
            } => return self.range_bits(id, value, selection, span, state, context),
            ExprKind::ElementSelect { value, index } => {
                self.unordered_operands(&[value, index])?;
                let ty = &self.design.expression(value).ty;
                let (range, stride) = if let VirType::FixedArray { range, element } = ty {
                    (*range, storage_shape(element)?.0)
                } else {
                    self.packed_dimension(ty)?
                };
                match self.element_index(index, Some(state)) {
                    arrays::ElementIndex::Fixed(Some(i))
                        if !matches!(ty, VirType::FixedArray { .. })
                            || self.static_prefix(value, state) =>
                    {
                        Self::offset(range, i).map(|i| (value, i * stride))
                    }
                    arrays::ElementIndex::Symbolic
                        if !matches!(ty, VirType::FixedArray { .. })
                            && span.width < stride
                            && self.projectable(value)? =>
                    {
                        let address = self.eval_expr(index, state, context)?;
                        let mut bits = self.formula.logic_x(span.width, false);
                        for (i, guard) in self.index_choices(
                            index,
                            i64::from(range.left.min(range.right)),
                            i64::from(range.left.max(range.right)),
                            Some(&address),
                        )? {
                            let low = Self::offset(range, i).unwrap() * stride + span.low;
                            let lane =
                                self.read_bits(value, BitRange { low, ..span }, state, context)?;
                            bits = self.formula.logic_ite(guard, lane, bits);
                        }
                        return arrays::cast_slice(&mut self.formula, bits, &expr.ty, span);
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some((base, offset)) = view {
            let bits = self.read_bits(
                base,
                BitRange {
                    low: offset + span.low,
                    ..span
                },
                state,
                context,
            )?;
            // A two-state union member, for example, coerces X/Z even when
            // the caller only asks for a subfield or a bit of that member.
            return if matches!(expr.kind, ExprKind::Member { .. }) || expr.ty.is_unpacked_storage()
            {
                arrays::cast_slice(&mut self.formula, bits, &expr.ty, span)
            } else {
                Ok(bits)
            };
        }
        let word = self.storage_expr(id, state, context)?;
        storage_bits(&mut self.formula, &expr.ty, word, span)
    }

    pub(super) fn projectable(&self, id: ExprId) -> Result<bool> {
        let effects = self.expression_effects(id)?;
        Ok(effects.writes.is_empty() && !effects.nondeterministic)
    }

    fn sequence_bits(
        &mut self,
        parts: &[ExprId],
        pattern: Option<&VirType>,
        width: u32,
        span: BitRange,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let mut elements = if let Some(ty) = pattern {
            let elements = arrays::pattern_elements(ty)?;
            if elements.len() != parts.len() {
                return Err(unsupported("incomplete assignment pattern"));
            }
            Some(elements)
        } else {
            None
        };
        let mut end = width;
        let mut word = None;
        for &part in parts {
            let src = self.design.expression(part);
            let target = elements.as_mut().map(|e| e.next().unwrap());
            if let Some(ty) = target {
                self.check_storage_assignment(ty, part)?;
            } else if let ExprKind::Replication { count, value } = src.kind
                && self.constant_integer(count)? == 0
            {
                self.eval_expr(value, state, context)?;
                continue;
            }
            let lane_width = match target {
                Some(ty) => storage_shape(ty)?.0,
                None => shape(&src.ty)?.0,
            };
            let low = end
                .checked_sub(lane_width)
                .ok_or_else(|| unsupported("invalid concatenation layout"))?;
            end = low;
            let Some(hit) = span.intersection(BitRange {
                low,
                width: lane_width,
            }) else {
                continue;
            };
            let lane = BitRange {
                low: hit.low - low,
                width: hit.width,
            };
            let bits = if let Some(ty) = target
                && lane_width != storage_shape(&src.ty)?.0
            {
                let value = self.storage_expr(part, state, context)?;
                let value = arrays::cast_storage(&mut self.formula, value, ty)?;
                self.formula
                    .logic_extract(value, lane.low + lane.width - 1, lane.low)
            } else {
                let bits = self.read_bits(part, lane, state, context)?;
                if let Some(ty) = target {
                    arrays::cast_slice(&mut self.formula, bits, ty, lane)?
                } else {
                    bits
                }
            };
            word = Some(match word {
                Some(high) => self.formula.logic_concat(high, bits),
                None => bits,
            });
        }
        word.filter(|v| end == 0 && v.width == span.width)
            .ok_or_else(|| unsupported("invalid concatenation layout"))
    }

    pub(super) fn signal_bits(
        &mut self,
        id: SignalId,
        span: BitRange,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let high = span.low + span.width - 1;
        if self.sampling_defaults
            || context == ExecutionContext::Initial
            || !self.drivers.contains_key(&id)
            || (context != ExecutionContext::Combinational && state.signals.contains_key(&id))
        {
            let word = self.signal(id, state, context)?;
            return storage_bits(&mut self.formula, &self.design.signal(id).ty, word, span);
        }
        self.record_signal_read(id, state, context);
        if let Some(word) = state.signals.get(&id) {
            if let Some(mask) = state.assigned.get(&id)
                && if matches!(self.design.signal(id).ty, VirType::FixedArray { .. }) {
                    let l = ArrayLayout::new(&self.design.signal(id).ty)?;
                    l.chunks(&mut self.formula, span)
                        .into_iter()
                        .all(|(key, hit, low)| {
                            let m = self.formula.select(mask.clone(), key);
                            definitely_written(
                                &mut self.formula,
                                &m,
                                BitRange {
                                    low,
                                    width: hit.width,
                                },
                            )
                        })
                } else {
                    definitely_written(&mut self.formula, mask, span)
                }
            {
                return storage_bits(
                    &mut self.formula,
                    &self.design.signal(id).ty,
                    word.clone(),
                    span,
                );
            }
            // An owned but not yet assigned lane cannot be read as a final
            // driver value. Disjoint sibling-owned lanes can be resolved normally.
            let owned = self
                .comb_output
                .and_then(|(p, _)| self.process_regions[&p].get(&id));
            // A read can straddle local writes and sibling drivers. Split only
            // at ownership boundaries, not into one symbolic state per bit.
            if let Some(regions) = owned {
                let end = high + 1;
                let mut cuts = vec![span.low, end];
                for r in regions.iter().filter_map(|r| r.intersection(span)) {
                    cuts.extend([r.low, r.low + r.width]);
                }
                cuts.sort_unstable();
                cuts.dedup();
                if cuts.len() > 2 {
                    let mut word = None;
                    for pair in cuts.windows(2).rev() {
                        let part = self.signal_bits(
                            id,
                            BitRange {
                                low: pair[0],
                                width: pair[1] - pair[0],
                            },
                            state,
                            context,
                        )?;
                        word = Some(match word {
                            None => part,
                            Some(high) => self.formula.logic_concat(high, part),
                        });
                    }
                    return Ok(word.expect("nonempty split"));
                }
            }
            if owned.is_none_or(|rs| rs.iter().any(|r| r.overlaps(span))) {
                return Err(unsupported(format!(
                    "incomplete combinational read of {}[{high}:{}]",
                    self.design.signal(id).name,
                    span.low
                )));
            }
        }
        if let Some(word) = self
            .before
            .get(&id)
            .filter(|_| !self.settling)
            .or_else(|| self.comb.signals.get(&id))
        {
            return storage_bits(
                &mut self.formula,
                &self.design.signal(id).ty,
                word.clone(),
                span,
            );
        }
        self.resolved_part(id, span, |b| b.driven_bits(id, span))
    }

    fn driven_bits(&mut self, id: SignalId, span: BitRange) -> Result<Logic> {
        let group = self.drivers[&id].clone();
        let mut bits = if let Some(old) = self.before.get(&id) {
            storage_bits(
                &mut self.formula,
                &self.design.signal(id).ty,
                old.clone(),
                span,
            )?
        } else {
            self.formula.logic_z(span.width, false)
        };
        let overlay = |this: &mut Self, bits: Logic, value: Logic, offset: u32, hit: BitRange| {
            let low = hit.low - offset;
            let value = this.formula.logic_extract(value, low + hit.width - 1, low);
            let guard = this.formula.boolean(true);
            PackedWrite {
                low: hit.low - span.low,
                value,
                guard,
            }
            .apply(&mut this.formula, bits)
        };
        for part in group.continuous.iter() {
            if let Some(hit) = span.intersection(part.dest) {
                let value = self.continuous_piece_slice(part, hit)?;
                bits = overlay(self, bits, value, hit.low, hit);
            }
        }
        for p in group.combinational {
            let hits: Vec<_> = self.process_regions[&p][&id]
                .iter()
                .filter_map(|r| span.intersection(*r))
                .collect();
            if hits.is_empty() {
                continue;
            }
            let mut frame = self.comb_frame(p)?;
            let body = self.design.process(p).body;
            let reads = self.statement_effects(body)?.reads;
            let mut skip = BTreeSet::new();
            self.plan_part(body, id, span, &reads, &mut skip)?;
            let outer_skip = std::mem::replace(&mut self.part_skip, skip);
            let outer = self.comb_output.replace((p, id));
            let result = self.execute_prefix(body, id, span, &mut frame);
            self.comb_output = outer;
            self.part_skip = outer_skip;
            result?;
            for hit in hits {
                let v = storage_bits(
                    &mut self.formula,
                    &self.design.signal(id).ty,
                    frame.signals[&id].clone(),
                    hit,
                )?;
                bits = overlay(self, bits, v, hit.low, hit);
            }
        }
        arrays::cast_slice(&mut self.formula, bits, &self.design.signal(id).ty, span)
    }

    /// A sequential suffix with no possible write to the requested lanes
    /// cannot affect their final value. Execute the prefix in a private frame;
    /// never publish its other outputs in the whole-process cache.
    fn execute_prefix(
        &mut self,
        stmt: StatementId,
        id: SignalId,
        span: BitRange,
        frame: &mut SymState,
    ) -> Result<()> {
        if let Statement::Block {
            kind: StatementBlockKind::Sequential,
            statements,
            ..
        } = self.design.statement(stmt)
        {
            for (i, child) in statements.iter().enumerate().rev() {
                if self.skip_comb_statement(*child) {
                    continue;
                }
                let mut writes = BTreeMap::new();
                self.collect_write_regions(*child, &mut writes)?;
                let writes = self.projection_regions(&writes)?;
                if writes
                    .get(&id)
                    .is_some_and(|rs| rs.iter().any(|r| r.overlaps(span)))
                {
                    for &before in &statements[..i] {
                        self.execute(before, frame, ExecutionContext::Combinational)?;
                    }
                    return self.execute_prefix(*child, id, span, frame);
                }
            }
            Ok(())
        } else {
            self.execute(stmt, frame, ExecutionContext::Combinational)
        }
    }
}
