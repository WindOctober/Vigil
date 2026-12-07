use super::*;
use crate::symbolic::formula::Node;

fn integral_builtin(
    f: &mut Formula,
    function: IntegralBuiltin,
    a: Logic,
    width: u32,
) -> Result<Logic> {
    Ok(match function {
        IntegralBuiltin::IsUnknown => {
            let known = f.is_known(a);
            let unknown = f.not(known);
            f.logic_from_bool(unknown)
        }
        IntegralBuiltin::CountOnes | IntegralBuiltin::OneHot | IntegralBuiltin::OneHot0 => {
            let width = width.max(32);
            let mut count = f.logic_known(width, 0, false);
            for i in 0..a.width {
                let bit = f.logic_extract(a.clone(), i, i);
                let one = f.is_true(bit);
                let one = f.logic_from_bool(one);
                let one = f.cast_logic(
                    one,
                    &VirType::Integral {
                        width: BitWidth(width),
                        signed: false,
                        four_state: false,
                    },
                )?;
                count = f.binary_logic(BinaryOp::Add, count, one)?;
            }
            if function == IntegralBuiltin::CountOnes {
                count
            } else {
                let one = f.logic_known(width, 1, false);
                f.binary_logic(
                    if function == IntegralBuiltin::OneHot {
                        BinaryOp::Equal
                    } else {
                        BinaryOp::LessEqual
                    },
                    count,
                    one,
                )?
            }
        }
        IntegralBuiltin::Clog2 => {
            // Slang treats the argument as unsigned and flattens X/Z to zero.
            let known = f.bv_not(a.special);
            let bits = f.bv("bvand", a.payload, known);
            let Node::Bits(bits) = bits.node() else {
                return Err(unsupported("nonconstant $clog2 is not supported"));
            };
            let bits = bits.trim_start_matches('0');
            let n = bits.len().saturating_sub(1)
                + usize::from(bits.get(1..).is_some_and(|b| b.contains('1')));
            f.logic_known(32, n as u64, true)
        }
    })
}

pub(super) fn stream_operands(stream: &StreamingConcat<ExprId>) -> Result<Vec<ExprId>> {
    if stream.streams.is_empty() {
        return Err(unsupported("empty streaming concatenation"));
    }
    stream
        .streams
        .iter()
        .map(|part| {
            if part.with.is_some() {
                Err(unsupported(
                    "streaming concatenation with-range is not supported",
                ))
            } else {
                Ok(part.operand)
            }
        })
        .collect()
}

// Reverse the order of slices, not the bits inside them. Build a balanced
// concat tree even for a bitwise reversal of a wide symbolic word.
fn reverse_slices(f: &mut Formula, bits: &Logic, size: u32, low: u32, end: u32) -> Logic {
    let count = (end - low).div_ceil(size);
    if count == 1 {
        return f.logic_extract(bits.clone(), end - 1, low);
    }
    let mid = low + (count / 2) * size;
    let high = reverse_slices(f, bits, size, low, mid);
    let tail = reverse_slices(f, bits, size, mid, end);
    f.logic_concat(high, tail)
}

fn cast_stream(f: &mut Formula, mut bits: Logic, ty: &VirType) -> Result<Logic> {
    let (width, _, _) = shape(ty)?;
    let padding = width
        .checked_sub(bits.width)
        .ok_or_else(|| unsupported("streaming concatenation wider than destination"))?;
    if padding > 0 {
        let zeros = f.logic_known(padding, 0, false);
        bits = f.logic_concat(bits, zeros);
    }
    f.cast_logic(bits, ty)
}

impl Builder<'_> {
    fn eval_streaming(
        &mut self,
        stream: &StreamingConcat<ExprId>,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let operands = stream_operands(stream)?;
        self.unordered_operands(&operands)?;
        let mut bits: Option<Logic> = None;
        for id in operands {
            let lane = self.eval_expr(id, state, context)?;
            bits = Some(if let Some(prefix) = bits {
                if u64::from(prefix.width) + u64::from(lane.width)
                    > u64::from(crate::solver::MAX_BIT_WIDTH)
                {
                    return Err(unsupported(
                        "streaming concatenation exceeds solver bit width",
                    ));
                }
                self.formula.logic_concat(prefix, lane)
            } else {
                lane
            });
        }
        let bits = bits.expect("nonempty stream");
        if stream.direction == StreamingDirection::RightToLeft {
            if stream.slice_size == 0 {
                return Err(unsupported("invalid streaming slice size"));
            }
            if stream.slice_size < u64::from(bits.width) {
                return Ok(reverse_slices(
                    &mut self.formula,
                    &bits,
                    stream.slice_size as u32,
                    0,
                    bits.width,
                ));
            }
        }
        Ok(Logic {
            signed: false,
            ..bits
        })
    }

    /// IEEE 1800 §11.4.13: membership is a four-state disjunction. Set
    /// members may be visited in any order and skipped after a definite hit;
    /// only read-only members are supported so their evaluation is unobservable.
    pub(super) fn matches_any(
        &mut self,
        subject: Logic,
        items: &[InsideItem],
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let mut result = self.formula.logic_known(1, 0, false);
        for &item in items {
            let hit = match item {
                InsideItem::Value(id) => {
                    let rhs = self.pure_expr(id, state, context)?;
                    self.formula
                        .binary_logic(BinaryOp::WildcardEqual, subject.clone(), rhs)?
                }
                InsideItem::Range { lower, upper } => {
                    let mut within = self.formula.logic_known(1, 1, false);
                    for (id, op) in [
                        (lower, BinaryOp::GreaterEqual),
                        (upper, BinaryOp::LessEqual),
                    ] {
                        if let Some(id) = id {
                            let bound = self.pure_expr(id, state, context)?;
                            let test = self.formula.binary_logic(op, subject.clone(), bound)?;
                            within =
                                self.formula
                                    .binary_logic(BinaryOp::LogicalAnd, within, test)?;
                        }
                    }
                    within
                }
            };
            result = self
                .formula
                .binary_logic(BinaryOp::LogicalOr, result, hit)?;
        }
        Ok(result)
    }

    pub(super) fn proof_observation(&self, id: VariableId) -> Result<Logic> {
        let (before, after) = &self.observations[&id];
        if self.sampling_operand || self.sampling_defaults {
            return Err(unsupported(
                "sample history must be defined from RTL, not a proof observation",
            ));
        }
        match self.sampling_frame {
            Some(SamplingFrame::Before | SamplingFrame::Execution) => Ok(before.clone()),
            Some(SamplingFrame::After) => Ok(after.clone()),
            None => Err(unsupported("proof observation outside a state predicate")),
        }
    }

    /// Pure observation: state-changing expressions are never evaluated and discarded.
    pub(super) fn pure_expr(
        &mut self,
        id: ExprId,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        self.check_pure(id)?;
        self.eval_expr(id, &mut state.clone(), context)
    }

    pub(super) fn pure_storage_expr(
        &mut self,
        id: ExprId,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        self.check_pure(id)?;
        self.storage_expr(id, &mut state.clone(), context)
    }

    fn check_pure(&self, id: ExprId) -> Result<()> {
        let effects = self.expression_effects(id)?;
        if effects.nondeterministic {
            return Err(unsupported("$urandom in a pure observation"));
        }
        if !effects.writes.is_empty() {
            return Err(unsupported(
                "side effects are not allowed in a pure observation",
            ));
        }
        Ok(())
    }

    pub(super) fn eval_expr(
        &mut self,
        id: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let expr = self.design.expression(id);
        if expr.ty.is_unpacked_storage() {
            return Err(unsupported(
                "unpacked aggregate used as an integral expression",
            ));
        }
        let result = match &expr.kind {
            ExprKind::Urandom => {
                if context != ExecutionContext::Initial
                    || self.sampling_defaults
                    || self.sampling_frame.is_some()
                {
                    return Err(unsupported(
                        "$urandom is only supported during source initialization",
                    ));
                }
                let n = self.next_urandom;
                self.next_urandom += 1;
                self.formula
                    .logic_input(&format!("urandom_init_{n}"), 32, false, false)
            }
            ExprKind::LValueReference => self
                .lvalue_read
                .clone()
                .ok_or_else(|| unsupported("lvalue reference outside a compound assignment"))?,
            ExprKind::Assignment(a) => return self.assignment(a, state, context, false),
            ExprKind::Update {
                target,
                decrement,
                postfix,
            } => return self.update_expr(target, *decrement, *postfix, state, context),
            ExprKind::Constant(bits) => return self.formula.logic_constant(bits, &expr.ty),
            ExprKind::Signal(id) => return self.signal(*id, state, context),
            ExprKind::SampledValue(sampled) => {
                return self.sampled_value(id, sampled, state, context);
            }
            ExprKind::Variable(id) => {
                if let Some(rigid) = self.rigid_locals.get(id) {
                    if self.sampling_operand || self.sampling_defaults {
                        return Err(unsupported(
                            "sample history must be defined from RTL, not a property local variable",
                        ));
                    }
                    return Ok(rigid.clone());
                }
                if self.observations.contains_key(id) {
                    return self.proof_observation(*id);
                }
                return state.locals.get(id).cloned().ok_or_else(|| {
                    unsupported("local read before assignment or unsupported static local storage")
                });
            }
            ExprKind::Call {
                function,
                arguments,
            } => {
                return self.function_call(*function, arguments, state, context);
            }
            ExprKind::Unary { op, operand } => {
                let a = self.eval_expr(*operand, state, context)?;
                self.formula.unary_logic(*op, a)?
            }
            ExprKind::Inside { value, items } => {
                if !self.expression_effects(*value)?.writes.is_empty() {
                    let operands = std::iter::once(*value)
                        .chain(items.iter().flat_map(|item| item.operands()))
                        .collect::<Vec<_>>();
                    self.unordered_operands(&operands)?;
                }
                let subject = self.eval_expr(*value, state, context)?;
                self.matches_any(subject, items, state, context)?
            }
            ExprKind::Binary { op, left, right } => {
                let ty = &self.design.expression(*left).ty;
                let rhs = &self.design.expression(*right).ty;
                if ty.is_unpacked_storage() || rhs.is_unpacked_storage() {
                    if !matches!(
                        op,
                        BinaryOp::Equal
                            | BinaryOp::NotEqual
                            | BinaryOp::CaseEqual
                            | BinaryOp::CaseNotEqual
                    ) {
                        return Err(unsupported(
                            "unpacked aggregate used as an integral expression",
                        ));
                    }
                    if !arrays::compatible_storage_types(ty, rhs)? {
                        return Err(unsupported("incompatible unpacked comparison"));
                    }
                    self.unordered_operands(&[*left, *right])?;
                    let a = self.storage_expr(*left, state, context)?;
                    let b = self.storage_expr(*right, state, context)?;
                    if matches!(op, BinaryOp::CaseEqual | BinaryOp::CaseNotEqual) {
                        let eq = arrays::storage_case_equal(&mut self.formula, ty, &a, &b)?;
                        let res = if *op == BinaryOp::CaseNotEqual {
                            self.formula.not(eq)
                        } else {
                            eq
                        };
                        self.formula.logic_from_bool(res)
                    } else if matches!(ty, VirType::FixedArray { .. }) {
                        ArrayLayout::new(ty)?.logical_equal(
                            &mut self.formula,
                            &a,
                            &b,
                            *op == BinaryOp::NotEqual,
                        )?
                    } else {
                        self.formula.binary_logic(*op, a, b)?
                    }
                } else if matches!(
                    op,
                    BinaryOp::LogicalAnd | BinaryOp::LogicalOr | BinaryOp::LogicalImplication
                ) {
                    let a = self.eval_expr(*left, state, context)?;
                    let skip = if *op == BinaryOp::LogicalOr {
                        self.formula.is_true(a.clone())
                    } else {
                        let negated = self.formula.unary_logic(UnaryOp::Not, a.clone())?;
                        self.formula.is_true(negated)
                    };
                    if matches!(skip.node(), Node::Bool(true)) {
                        self.formula
                            .logic_known(1, u64::from(*op != BinaryOp::LogicalAnd), false)
                    } else {
                        let mut evaluated = state.clone();
                        let b = self.eval_expr(*right, &mut evaluated, context)?;
                        *state = self.merge(skip, state.clone(), evaluated)?;
                        self.formula.binary_logic(*op, a, b)?
                    }
                } else {
                    self.unordered_operands(&[*left, *right])?;
                    let a = self.eval_expr(*left, state, context)?;
                    let b = self.eval_expr(*right, state, context)?;
                    self.formula.binary_logic(*op, a, b)?
                }
            }
            ExprKind::Ternary {
                condition,
                when_true,
                when_false,
            } => self.ternary(
                &expr.ty,
                *condition,
                *when_true,
                *when_false,
                state,
                context,
            )?,
            // The shared result path checks the width and attaches Slang's signedness.
            // A signing conversion alone does not resize or coerce unknown bits.
            ExprKind::Cast {
                kind: ConversionKind::Signing,
                value,
                ..
            } => self.eval_expr(*value, state, context)?,
            ExprKind::StreamingConcat(stream) => {
                let bits = self.eval_streaming(stream, state, context)?;
                // Slang types an intermediate bitstream as void (including nested streams).
                return if expr.ty == VirType::Void {
                    Ok(bits)
                } else {
                    cast_stream(&mut self.formula, bits, &expr.ty)
                };
            }
            ExprKind::Cast {
                kind: ConversionKind::StreamingConcat,
                value,
                ..
            } => {
                let bits = self.eval_expr(*value, state, context)?;
                return cast_stream(&mut self.formula, bits, &expr.ty);
            }
            ExprKind::Cast { kind, value, .. } => {
                if !matches!(
                    kind,
                    ConversionKind::Implicit
                        | ConversionKind::Explicit
                        | ConversionKind::Propagated
                ) {
                    return Err(unsupported("bitstream conversion requires a packing model"));
                }
                let source_ty = &self.design.expression(*value).ty;
                let mut value = self.eval_expr(*value, state, context)?;
                if shape(source_ty)? == shape(&expr.ty)? {
                    return Ok(value);
                }
                if *kind == ConversionKind::Propagated {
                    value.signed = shape(&expr.ty)?.1;
                }
                return self.formula.cast_logic(value, &expr.ty);
            }
            ExprKind::Concat(parts) => {
                self.unordered_operands(parts)?;
                let mut result = None;
                for &part in parts {
                    if let ExprKind::Replication { count, value } =
                        self.design.expression(part).kind
                        && self.constant_integer(count)? == 0
                    {
                        // IEEE 1800 §11.4.12.1: no bits, but the operand still executes once.
                        self.eval_expr(value, state, context)?;
                        continue;
                    }
                    let value = self.eval_expr(part, state, context)?;
                    result = Some(match result {
                        Some(prefix) => self.formula.logic_concat(prefix, value),
                        None => value,
                    });
                }
                result.ok_or_else(|| unsupported("concatenation has no positive-width operand"))?
            }
            ExprKind::AssignmentPattern(parts) => {
                self.assignment_pattern(&expr.ty, parts, state, context)?
            }
            ExprKind::Replication { count, value } => {
                let count = self.constant_integer(*count)?;
                if count == 0 {
                    return Err(unsupported("zero replication outside a concatenation"));
                }
                if !(1..=65536).contains(&count) {
                    return Err(unsupported(
                        "replication count exceeds symbolic resource limit",
                    ));
                }
                let value = self.eval_expr(*value, state, context)?;
                let mut result = value.clone();
                for _ in 1..count {
                    result = self.formula.logic_concat(result, value.clone());
                }
                result
            }
            ExprKind::Member { value, field } => {
                self.member_value(*value, *field, state, context)?
            }
            ExprKind::ElementSelect { value, index } => {
                self.element(*value, *index, state, context)?
            }
            ExprKind::RangeSelect { .. } => self.read_bits(
                id,
                packed_writes::BitRange {
                    low: 0,
                    width: shape(&expr.ty)?.0,
                },
                state,
                context,
            )?,
            ExprKind::EnumStep {
                receiver,
                count,
                backwards,
                members,
                default,
            } => {
                if let Some(count) = count {
                    self.unordered_operands(&[*receiver, *count])?;
                }
                let value = self.eval_expr(*receiver, state, context)?;
                let step = match count {
                    Some(id) => self.eval_expr(*id, state, context)?,
                    None => self.formula.logic_known(32, 1, false),
                };
                if step.width != 32
                    || self.formula.is_known(step.clone()) != self.formula.boolean(true)
                {
                    return Err(unsupported(
                        "enum step count must be a known-bit unsigned int",
                    ));
                }
                let table = members
                    .iter()
                    .map(|&id| self.eval_expr(id, state, context))
                    .collect::<Result<Vec<_>>>()?;
                let fallback = self.eval_expr(*default, state, context)?;
                self.enum_step(value, step, *backwards, &table, fallback)?
            }
            ExprKind::IntegralCall { function, argument } => {
                let a = self.eval_expr(*argument, state, context)?;
                integral_builtin(&mut self.formula, *function, a, shape(&expr.ty)?.0)?
            }
            _ => {
                return Err(unsupported(format!(
                    "unsupported transition expression {:?}",
                    expr.kind
                )));
            }
        };
        let (width, signed, _) = shape(&expr.ty)?;
        if result.width != width {
            return Err(unsupported(format!(
                "resolved expression width mismatch at {id:?}: {} vs {width}",
                result.width
            )));
        }
        // IEEE 11.3.4: operators on two-state operands can still produce X
        // (notably division by zero). Only actual conversions / stores coerce it.
        Ok(Logic { signed, ..result })
    }

    pub(super) fn ternary(
        &mut self,
        ty: &VirType,
        condition: ExprId,
        when_true: ExprId,
        when_false: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        for arm in [when_true, when_false] {
            self.check_storage_assignment(ty, arm)?;
        }
        let c = self.eval_expr(condition, state, context)?;
        let truth = self.formula.truth(c.clone());
        let known = self.formula.is_known(truth.clone());
        let yes = self.formula.is_true(truth);
        let not_yes = self.formula.not(yes.clone());
        let no = self.formula.and(known.clone(), not_yes);
        for (guard, arm) in [(&yes, when_true), (&no, when_false)] {
            if matches!(guard.node(), Node::Bool(true)) {
                return self.storage_expr(arm, state, context);
            }
        }
        // Both arms execute only for ambiguous truth (1X is definitely true).
        if known != self.formula.boolean(true) {
            self.unordered_operands(&[when_true, when_false])?;
        }
        let mut yes_state = state.clone();
        let a = self.storage_expr(when_true, &mut yes_state, context)?;
        let mut before_no = self.merge(no, state.clone(), yes_state.clone())?;
        let b = self.storage_expr(when_false, &mut before_no, context)?;
        *state = self.merge(yes.clone(), yes_state, before_no)?;
        if matches!(ty, VirType::UnpackedStruct { .. }) {
            let selected = self.formula.logic_ite(yes, a.clone(), b.clone());
            if known == self.formula.boolean(true) {
                return Ok(selected);
            }
            let eq = arrays::storage_case_equal(&mut self.formula, ty, &a, &b)?;
            let default = storage_default(&mut self.formula, ty)?;
            let ambiguous = self.formula.logic_ite(eq, a, default);
            return Ok(self.formula.logic_ite(known, selected, ambiguous));
        }
        if matches!(ty, VirType::FixedArray { .. }) {
            let selected = self.formula.logic_ite(yes, a.clone(), b.clone());
            if known == self.formula.boolean(true) {
                return Ok(selected);
            }
            let layout = ArrayLayout::new(ty)?;
            let count = layout
                .total_elements()
                .filter(|&n| n <= 64)
                .ok_or_else(|| {
                    unsupported("ambiguous four-state conditional over large unpacked array")
                })?;
            let (_, elem_signed, _) = storage_shape(&layout.leaf)?;
            let elem_unpacked = matches!(layout.leaf, VirType::UnpackedStruct { .. });
            let elem_default = elem_unpacked
                .then(|| storage_default(&mut self.formula, &layout.leaf))
                .transpose()?;
            let mut merged = layout.default(&mut self.formula, false);
            for ordinal in 0..count {
                let k = layout.key(&mut self.formula, ordinal);
                let ea = layout.select(&mut self.formula, &a, k.clone());
                let eb = layout.select(&mut self.formula, &b, k.clone());
                let combined = if elem_unpacked {
                    let eq = arrays::storage_case_equal(&mut self.formula, &layout.leaf, &ea, &eb)?;
                    self.formula
                        .logic_ite(eq, ea, elem_default.clone().unwrap())
                } else {
                    let combined = self.formula.conditional(
                        c.clone(),
                        Logic {
                            signed: elem_signed,
                            ..ea
                        },
                        Logic {
                            signed: elem_signed,
                            ..eb
                        },
                    );
                    arrays::cast_storage(&mut self.formula, combined, &layout.leaf)?
                };
                merged = layout.store(&mut self.formula, merged, k, combined);
            }
            return Ok(self.formula.logic_ite(known, selected, merged));
        }
        let (width, signed, _) = storage_shape(ty)?;
        if a.width != width || b.width != width {
            return Err(unsupported("unresolved conditional operand widths"));
        }
        Ok(self
            .formula
            .conditional(c, Logic { signed, ..a }, Logic { signed, ..b }))
    }

    /// Walk declaration ordinals, not the (possibly sparse) encoded values.
    fn enum_step(
        &mut self,
        value: Logic,
        step: Logic,
        backwards: bool,
        table: &[Logic],
        fallback: Logic,
    ) -> Result<Logic> {
        let len = table.len();
        if len == 0 {
            return Err(unsupported("empty enum step table"));
        }
        let f = &mut self.formula;
        // Most RTL uses next()/prev() to iterate: a fixed rotation needs just
        // one lookup and folds to a literal when the current member is known.
        if let Node::Bits(bits) = step.payload.node() {
            let offset = u32::from_str_radix(bits, 2).unwrap() as usize % len;
            let offset = if backwards { len - offset } else { offset };
            let mut result = fallback;
            for (i, member) in table.iter().enumerate() {
                let hit = f.same_value(value.clone(), member.clone());
                result = f.logic_ite(hit, table[(i + offset) % len].clone(), result);
            }
            return Ok(result);
        }
        // For a runtime distance decode once, rotate modulo len, then encode.
        // The extra bit keeps addition / backward wrap from overflowing u32.
        let size = f.bits(33, len as u64);
        let mut ordinal = f.bits(33, 0);
        let mut valid = f.boolean(false);
        for (i, member) in table.iter().enumerate() {
            let hit = f.same_value(value.clone(), member.clone());
            valid = f.or(valid, hit.clone());
            let index = f.bits(33, i as u64);
            ordinal = f.ite(hit, index, ordinal);
        }
        let count = f.resize(step.payload, 33, false);
        let mut offset = f.bv("bvurem", count, size.clone());
        if backwards {
            offset = f.bv("bvsub", size.clone(), offset);
        }
        let advanced = f.bv("bvadd", ordinal, offset);
        let target = f.bv("bvurem", advanced, size);
        let mut result = table[0].clone();
        for (i, member) in table.iter().enumerate().skip(1) {
            let index = f.bits(33, i as u64);
            let hit = f.eq(target.clone(), index);
            result = f.logic_ite(hit, member.clone(), result);
        }
        Ok(f.logic_ite(valid, result, fallback))
    }

    pub(super) fn constant_integer(&self, id: ExprId) -> Result<i64> {
        self.integer_in(id, None)
    }

    pub(super) fn integer_in(&self, id: ExprId, state: Option<&SymState>) -> Result<i64> {
        let expr = self.design.expression(id);
        let (width, signed, _) = shape(&expr.ty)?;
        if width > 63 {
            // A wide literal can still denote a small static SV index. Do not
            // force an address mux simply because e.g. 64'd2 was used for 2.
            if let ExprKind::Constant(bits) = &expr.kind
                && bits.x_mask.iter().chain(&bits.z_mask).all(|&w| w == 0)
            {
                let low = bits.value[0];
                // IndexRange bounds are i32. Restrict this wider-literal path
                // to that range to keep arithmetic on selection offsets bounded.
                let index = i64::from(low as i32);
                if (index >= 0 || signed)
                    && low == index as u64
                    && bits.value.iter().enumerate().skip(1).all(|(n, &w)| {
                        let valid = (width as usize - n * 64).min(64);
                        w == if index < 0 {
                            u64::MAX >> (64 - valid)
                        } else {
                            0
                        }
                    })
                {
                    return Ok(index);
                }
            }
            return Err(unsupported("oversized selection/count constant"));
        }
        let integer = |id| self.integer_in(id, state);
        let raw = |id| -> Result<(u32, u64)> {
            let (w, _, _) = shape(&self.design.expression(id).ty)?;
            if w > 63 {
                return Err(unsupported("oversized selection/count constant"));
            }
            Ok((w, integer(id)? as u64 & ((1 << w) - 1)))
        };
        let operand = |id| -> Result<Logic> {
            let n = integer(id)?;
            let expr = self.design.expression(id);
            let (w, signed, _) = shape(&expr.ty)?;
            let mut f = self.formula.clone();
            if w > 63
                && let ExprKind::Constant(bits) = &expr.kind
            {
                f.logic_constant(bits, &expr.ty)
            } else {
                Ok(f.logic_known(w, n as u64, signed))
            }
        };
        let mut f = self.formula.clone();
        let known = |bits: Logic| match arrays::ElementIndex::evaluated(&bits) {
            arrays::ElementIndex::Fixed(Some(n)) => Ok(i128::from(n)),
            _ => Err(unsupported("unknown selection/count")),
        };
        // Extract narrow fields and lanes without narrowing the enclosing literal.
        let slice = |id, low: i128| -> Result<i128> {
            let src = self.design.expression(id);
            if low < 0 || low + i128::from(width) > i128::from(shape(&src.ty)?.0) {
                return Err(unsupported("out-of-bounds constant selection"));
            }
            let low = low as u32;
            if let ExprKind::Constant(bits) = &src.kind {
                let mut n = 0;
                for bit in 0..width {
                    let pos = low + bit;
                    let word = (pos / 64) as usize;
                    let mask = 1 << (pos % 64);
                    if (bits.x_mask[word] | bits.z_mask[word]) & mask != 0 {
                        return Err(unsupported("unknown selection/count"));
                    }
                    n |= i128::from(bits.value[word] & mask != 0) << bit;
                }
                Ok(n)
            } else {
                Ok(i128::from(raw(id)?.1 >> low))
            }
        };
        let value = match &expr.kind {
            ExprKind::Variable(var)
                if let Some(arrays::ElementIndex::Fixed(Some(i))) = state
                    .and_then(|s| s.locals.get(var))
                    .map(arrays::ElementIndex::evaluated) =>
            {
                i128::from(i)
            }
            ExprKind::Member { value, field } => {
                let record = self.design.expression(*value);
                let field = record
                    .ty
                    .record_field(*field)
                    .ok_or_else(|| unsupported("invalid constant member"))?;
                slice(*value, i128::from(field.offset))?
            }
            ExprKind::ElementSelect { value, index } => {
                let base = self.design.expression(*value);
                let i = integer(*index)?;
                if let (VirType::FixedArray { range, .. }, ExprKind::ArrayConstant(items)) =
                    (&base.ty, &base.kind)
                {
                    Self::offset(*range, i)
                        .ok_or_else(|| unsupported("out-of-bounds constant selection"))?;
                    i128::from(integer(items[i.abs_diff(i64::from(range.left)) as usize])?)
                } else {
                    let (range, stride) = self.packed_dimension(&base.ty)?;
                    let offset = Self::offset(range, i)
                        .ok_or_else(|| unsupported("out-of-bounds constant selection"))?;
                    slice(*value, i128::from(offset) * i128::from(stride))?
                }
            }
            ExprKind::RangeSelect { value, selection } => {
                let range =
                    self.packed_selection(&self.design.expression(*value).ty, selection, state)?;
                slice(*value, range.low(range.start.clone()?))?
            }
            ExprKind::IntegralCall { function, argument } => known(integral_builtin(
                &mut f,
                *function,
                operand(*argument)?,
                width,
            )?)?,
            ExprKind::Concat(parts) => {
                let mut n = 0;
                for &part in parts {
                    if let ExprKind::Replication { count, value } =
                        self.design.expression(part).kind
                        && self.constant_integer(count)? == 0
                    {
                        integer(value)?;
                        continue;
                    }
                    let (w, bits) = raw(part)?;
                    n = (n << w) | i128::from(bits);
                }
                n
            }
            ExprKind::Replication { count, value } => {
                let count = self.constant_integer(*count)?;
                let (w, bits) = raw(*value)?;
                if count <= 0 || count.checked_mul(i64::from(w)) != Some(i64::from(width)) {
                    return Err(unsupported("invalid constant replication width"));
                }
                (0..count).fold(0, |n, _| (n << w) | i128::from(bits))
            }
            ExprKind::Inside { value, items } => {
                let subject = operand(*value)?;
                let mut compare =
                    |op, id| known(f.binary_logic(op, subject.clone(), operand(id)?)?);
                let mut hit = false;
                for &item in items {
                    hit |= match item {
                        InsideItem::Value(id) => compare(BinaryOp::Equal, id)? != 0,
                        InsideItem::Range { lower, upper } => {
                            let low = lower
                                .map(|id| compare(BinaryOp::GreaterEqual, id))
                                .transpose()?;
                            let high = upper
                                .map(|id| compare(BinaryOp::LessEqual, id))
                                .transpose()?;
                            low != Some(0) && high != Some(0)
                        }
                    };
                }
                i128::from(hit)
            }
            ExprKind::Constant(bits) => {
                if bits.x_mask.iter().chain(&bits.z_mask).any(|&w| w != 0) {
                    return Err(unsupported("unknown selection/count"));
                }
                i128::from(bits.value[0])
            }
            ExprKind::Cast { kind, value, .. }
                if matches!(
                    kind,
                    ConversionKind::Implicit
                        | ConversionKind::Explicit
                        | ConversionKind::Signing
                        | ConversionKind::Propagated
                ) =>
            {
                let mut bits = operand(*value)?;
                if *kind == ConversionKind::Propagated {
                    bits.signed = signed;
                }
                known(f.cast_logic(bits, &expr.ty)?)?
            }
            ExprKind::Unary { op, operand: id } => known(f.unary_logic(*op, operand(*id)?)?)?,
            ExprKind::Binary { op, left, right } => {
                let lhs = operand(*left)?;
                match op {
                    BinaryOp::LogicalAnd if known(lhs.clone())? == 0 => 0,
                    BinaryOp::LogicalOr if known(lhs.clone())? != 0 => 1,
                    BinaryOp::LogicalImplication if known(lhs.clone())? == 0 => 1,
                    _ => known(f.binary_logic(*op, lhs, operand(*right)?)?)?,
                }
            }
            ExprKind::Ternary {
                condition,
                when_true,
                when_false,
            } => i128::from(if integer(*condition)? != 0 {
                integer(*when_true)?
            } else {
                integer(*when_false)?
            }),
            _ => {
                return Err(unsupported(format!(
                    "selection/count is not a supported constant at {id:?}"
                )));
            }
        };
        let value = value & ((1i128 << width) - 1);
        Ok(if signed && value & (1i128 << (width - 1)) != 0 {
            (value - (1i128 << width)) as i64
        } else {
            value as i64
        })
    }

    pub(super) fn packed_dimension(&self, ty: &VirType) -> Result<(IndexRange, u32)> {
        match ty {
            VirType::Integral { width, .. } | VirType::PackedAggregate { width, .. } => Ok((
                IndexRange {
                    left: i32::try_from(width.get() - 1)
                        .map_err(|_| unsupported("oversized packed dimension"))?,
                    right: 0,
                },
                1,
            )),
            VirType::PackedArray { element, range, .. } => Ok((*range, shape(element)?.0)),
            _ => Err(unsupported(
                "selection requires a packed value or constant array",
            )),
        }
    }

    pub(super) fn offset(range: IndexRange, index: i64) -> Option<u32> {
        if index < i64::from(range.left.min(range.right))
            || index > i64::from(range.left.max(range.right))
        {
            return None;
        }
        Some(if range.left >= range.right {
            index - i64::from(range.right)
        } else {
            i64::from(range.right) - index
        } as u32)
    }

    pub(super) fn element(
        &mut self,
        value: ExprId,
        index: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        self.unordered_operands(&[value, index])?;
        let ty = &self.design.expression(value).ty;
        let mut address = self.element_index(index, Some(state));
        let mut evaluated = None;
        if matches!(address, arrays::ElementIndex::Symbolic) {
            // An induction expression (e.g. i - 1) may already select one
            // concrete lane. Do not read the unfinished rest of the word.
            let bits = self.eval_expr(index, state, context)?;
            address = arrays::ElementIndex::evaluated(&bits);
            evaluated = Some(bits);
        }
        let (range, element_width, four) = if let VirType::FixedArray { range, element } = ty {
            let (width, _, four) = storage_shape(element)?;
            (*range, width, four)
        } else {
            let (range, width) = self.packed_dimension(ty)?;
            (range, width, shape(ty)?.2)
        };
        // Preserve direct lookup in constant parameter tables, without first
        // assembling the whole table or imposing a symbolic-address budget.
        if let ExprKind::ArrayConstant(items) = &self.design.expression(value).kind
            && let arrays::ElementIndex::Fixed(Some(i)) = address
            && Self::offset(range, i).is_some()
        {
            let item = items[(i - i64::from(range.left)).unsigned_abs() as usize];
            return self.storage_expr(item, state, context);
        }
        if let arrays::ElementIndex::Fixed(Some(i)) = address
            && (!matches!(ty, VirType::FixedArray { .. }) || self.static_prefix(value, state))
            && let Some(i) = Self::offset(range, i)
        {
            if let VirType::FixedArray { element, .. } = ty
                && matches!(**element, VirType::FixedArray { .. })
            {
                if self.projectable(value)? {
                    let sub = ArrayLayout::new(element)?;
                    let mut row = sub.default(&mut self.formula, false);
                    for ordinal in 0..sub.count() {
                        let low = i * element_width + (sub.count() - 1 - ordinal) * sub.elem_width;
                        let word = self.read_bits(
                            value,
                            packed_writes::BitRange {
                                low,
                                width: sub.elem_width,
                            },
                            state,
                            context,
                        )?;
                        let key = sub.key(&mut self.formula, ordinal);
                        row = sub.store(&mut self.formula, row, key, word);
                    }
                    return Ok(row);
                }
            } else {
                return self.read_bits(
                    value,
                    packed_writes::BitRange {
                        low: i * element_width,
                        width: element_width,
                    },
                    state,
                    context,
                );
            }
        }
        if let VirType::FixedArray { element, .. } = ty {
            let idx = match evaluated {
                Some(v) => v,
                None => self.eval_expr(index, state, context)?,
            };
            let (mut key, mut valid) = ArrayLayout::address(&mut self.formula, range, idx);
            let mut root = value;
            while let ExprKind::ElementSelect { value: base, index } =
                self.design.expression(root).kind
            {
                let VirType::FixedArray { range, .. } = self.design.expression(base).ty else {
                    break;
                };
                self.unordered_operands(&[base, index])?;
                let idx = self.eval_expr(index, state, context)?;
                let (hi, ok) = ArrayLayout::address(&mut self.formula, range, idx);
                key = self.formula.concat(hi, key);
                valid = self.formula.and(ok, valid);
                root = base;
            }
            let a = self.aggregate_snapshot(root, state, context)?;
            let layout = ArrayLayout::new(&self.design.expression(root).ty)?;
            let default = storage_default(&mut self.formula, element)?;
            if matches!(**element, VirType::FixedArray { .. }) {
                let sub = ArrayLayout::new(element)?;
                let mut row = default.clone();
                for i in 0..sub.count() {
                    let lo = sub.key(&mut self.formula, i);
                    let k = self.formula.concat(key.clone(), lo.clone());
                    let word = layout.select(&mut self.formula, &a, k);
                    row = sub.store(&mut self.formula, row, lo, word);
                }
                return Ok(self.formula.logic_ite(valid, row, default));
            }
            let mut word = layout.select(&mut self.formula, &a, key);
            word.signed = default.signed;
            return Ok(self.formula.logic_ite(valid, word, default));
        }
        let a = self.eval_expr(value, state, context)?;
        if let arrays::ElementIndex::Fixed(_) = address {
            return Ok(if four {
                self.formula.logic_x(element_width, false)
            } else {
                self.formula.logic_known(element_width, 0, false)
            });
        }
        let mut result = if four {
            self.formula.logic_x(element_width, false)
        } else {
            self.formula.logic_known(element_width, 0, false)
        };
        for (index, guard) in self.index_choices(
            index,
            i64::from(range.left.min(range.right)),
            i64::from(range.left.max(range.right)),
            evaluated.as_ref(),
        )? {
            let offset = Self::offset(range, index).unwrap();
            let selected = self.formula.logic_extract(
                a.clone(),
                (offset + 1) * element_width - 1,
                offset * element_width,
            );
            result = self.formula.logic_ite(guard, selected, result);
        }
        Ok(result)
    }
}
