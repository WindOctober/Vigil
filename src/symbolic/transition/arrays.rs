//! Type-directed storage conversions, defaults, and assignment patterns.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum ElementIndex {
    Fixed(Option<i64>), // None: a literal containing X/Z, or outside representable indices.
    Symbolic,
}

impl ElementIndex {
    pub(super) fn evaluated(v: &Logic) -> Self {
        use crate::symbolic::formula::Node;
        let (Node::Bits(x), Node::Bits(s)) = (v.payload.node(), v.special.node()) else {
            return Self::Symbolic;
        };
        if s.contains('1') {
            return Self::Fixed(None);
        }
        let bits = num_bigint::BigInt::parse_bytes(x.as_bytes(), 2).unwrap();
        let bits = if v.signed && x.starts_with('1') {
            bits - (num_bigint::BigInt::from(1) << x.len())
        } else {
            bits
        };
        Self::Fixed(i64::try_from(bits).ok())
    }
}

pub(crate) fn storage_shape(ty: &VirType) -> Result<(u32, bool, bool)> {
    if let VirType::UnpackedStruct { fields } = ty {
        let mut width = 0u64;
        let mut four = false;
        for field in fields.iter() {
            if matches!(field.ty, VirType::FixedArray { .. }) {
                return Err(unsupported("array-valued unpacked record member"));
            }
            let (bits, _, unknown) = storage_shape(&field.ty)?;
            width += u64::from(bits);
            four |= unknown;
            if width > u64::from(u32::MAX) {
                return Err(unsupported("unpacked struct exceeds storage limit"));
            }
        }
        return Ok((width as u32, false, four));
    }
    let VirType::FixedArray { element, range } = ty else {
        return shape(ty);
    };
    let (stride, _, four) = storage_shape(element)?;
    let width = u64::from(stride) * (u64::from(range.left.abs_diff(range.right)) + 1);
    if width > u64::from(u32::MAX) {
        return Err(unsupported("array projection coordinate overflow"));
    }
    Ok((width as u32, false, four))
}

// Fixed dimensions copy in declaration order; SMT keys index each dimension from its left bound.
pub(super) fn compatible_storage_types(dest: &VirType, actual: &VirType) -> Result<bool> {
    Ok(match (dest, actual) {
        (
            VirType::FixedArray {
                range: dr,
                element: de,
            },
            VirType::FixedArray {
                range: sr,
                element: se,
            },
        ) => {
            dr.left.abs_diff(dr.right) == sr.left.abs_diff(sr.right)
                && compatible_storage_types(de, se)?
        }
        (VirType::UnpackedStruct { fields: df }, VirType::UnpackedStruct { fields: sf }) => {
            df == sf
        }
        _ if !dest.is_unpacked_storage() && !actual.is_unpacked_storage() => {
            shape(dest)? == shape(actual)?
        }
        _ => false,
    })
}

pub(super) fn storage_case_equal(
    f: &mut Formula,
    ty: &VirType,
    a: &Logic,
    b: &Logic,
) -> Result<BoolTerm> {
    if matches!(ty, VirType::FixedArray { .. }) {
        return ArrayLayout::new(ty)?.case_equal(f, a, b);
    }
    let sort = crate::symbolic::formula::Sort::Bits(storage_shape(ty)?.0);
    if [a, b]
        .iter()
        .any(|v| v.payload.sort() != sort || v.special.sort() != sort)
    {
        return Err(unsupported("storage comparison width mismatch"));
    }
    Ok(f.same_value(a.clone(), b.clone()))
}

fn contains_record(ty: &VirType) -> bool {
    match ty {
        VirType::UnpackedStruct { .. } => true,
        VirType::FixedArray { element, .. } => contains_record(element),
        _ => false,
    }
}

/// One bit for each storage bit whose declared type admits X/Z. Packed
/// leaves retain their integral type's rules; unpacked members remain separate.
pub(crate) fn special_mask(ty: &VirType) -> Result<String> {
    match ty {
        VirType::UnpackedStruct { fields } => fields.iter().map(|f| special_mask(&f.ty)).collect(),
        VirType::FixedArray { .. } => Err(unsupported("expected array leaf type")),
        _ => {
            let (w, _, four) = shape(ty)?;
            Ok(if four { "1" } else { "0" }.repeat(w as usize))
        }
    }
}

/// Encoding an unpacked snapshot does not give it SV integral conversion semantics.
pub(crate) fn cast_storage(f: &mut Formula, value: Logic, ty: &VirType) -> Result<Logic> {
    if matches!(ty, VirType::FixedArray { .. }) {
        let l = ArrayLayout::new(ty)?;
        if !l.matches(&value) {
            return Err(unsupported("array layout mismatch"));
        }
        return Ok(value);
    }
    if ty.is_unpacked_storage() {
        let (width, signed, _) = storage_shape(ty)?;
        if width != value.width {
            return Err(unsupported("aggregate storage width mismatch"));
        }
        let bits = cast_slice(f, value, ty, packed_writes::BitRange { low: 0, width })?;
        Ok(Logic { signed, ..bits })
    } else {
        f.cast_logic(value, ty)
    }
}

/// Apply the same storage conversion to a slice without requesting the rest.
pub(super) fn cast_slice(
    f: &mut Formula,
    bits: Logic,
    ty: &VirType,
    span: packed_writes::BitRange,
) -> Result<Logic> {
    let (width, _, four) = storage_shape(ty)?;
    if four && ty.is_unpacked_storage() && contains_record(ty) {
        let mut leaf = ty;
        while let VirType::FixedArray { element, .. } = leaf {
            leaf = element;
        }
        let mask = special_mask(leaf)?;
        let digits: String = (width - span.low - span.width..width - span.low)
            .map(|i| char::from(mask.as_bytes()[i as usize % mask.len()]))
            .collect();
        if !digits.contains('0') {
            return Ok(Logic {
                signed: false,
                ..bits
            });
        }
        let mask = f.binary_literal(digits);
        let prohibited = f.bv_not(mask.clone());
        let unknown = f.bv("bvand", bits.special.clone(), prohibited);
        let keep = f.bv_not(unknown);
        return Ok(Logic {
            payload: f.bv("bvand", bits.payload, keep),
            special: f.bv("bvand", bits.special, mask),
            signed: false,
            ..bits
        });
    }
    f.cast_logic(
        bits,
        &VirType::Integral {
            width: BitWidth(span.width),
            signed: false,
            four_state: four,
        },
    )
}

pub(super) fn pattern_elements(
    ty: &VirType,
) -> Result<Box<dyn ExactSizeIterator<Item = &VirType> + '_>> {
    Ok(match ty {
        VirType::PackedAggregate {
            kind: PackedAggregateKind::Struct,
            fields,
            ..
        }
        | VirType::UnpackedStruct { fields } => Box::new(fields.iter().map(|f| &f.ty)),
        VirType::PackedArray { range, element, .. } | VirType::FixedArray { range, element } => {
            let count = range.left.abs_diff(range.right) as usize + 1;
            Box::new(std::iter::repeat_n(element.as_ref(), count))
        }
        _ => {
            return Err(unsupported(
                "assignment pattern requires a struct or fixed-size array",
            ));
        }
    })
}

pub(super) fn constrain_storage_domain(
    f: &mut Formula,
    ty: &VirType,
    v: &Logic,
    domain: &mut BoolTerm,
) -> Result<()> {
    if !matches!(ty, VirType::FixedArray { .. }) && contains_record(ty) {
        let canonical = cast_storage(f, v.clone(), ty)?;
        let valid = f.eq(v.special(), canonical.special());
        *domain = f.and(domain.clone(), valid);
    }
    Ok(())
}

impl Builder<'_> {
    pub(super) fn typed_storage_domains(&mut self) -> Result<(BoolTerm, BoolTerm)> {
        let mut pre = self.formula.boolean(true);
        let mut post = pre.clone();
        for (ty, a, b) in self
            .before
            .iter()
            .map(|(id, v)| (&self.design.signal(*id).ty, v, &self.after[id]))
            .chain(
                self.inputs
                    .iter()
                    .map(|(id, v)| (&self.design.signal(*id).ty, &v.before, &v.sampled)),
            )
        {
            constrain_storage_domain(&mut self.formula, ty, a, &mut pre)?;
            constrain_storage_domain(&mut self.formula, ty, b, &mut post)?;
        }
        Ok((pre, post))
    }

    pub(super) fn element_index(&self, index: ExprId, state: Option<&SymState>) -> ElementIndex {
        // A local induction variable is not an elaboration constant. Its value
        // can nevertheless select one lane without building an address mux.
        if let ExprKind::Variable(id) = self.design.expression(index).kind
            && let Some(v) = state.and_then(|s| s.locals.get(&id))
        {
            return ElementIndex::evaluated(v);
        }
        match self.integer_in(index, state) {
            Ok(i) => ElementIndex::Fixed(Some(i)),
            Err(_) if matches!(self.design.expression(index).kind, ExprKind::Constant(_)) => {
                ElementIndex::Fixed(None)
            }
            Err(_) => ElementIndex::Symbolic,
        }
    }

    pub(super) fn static_prefix(&self, mut base: ExprId, state: &SymState) -> bool {
        while let ExprKind::ElementSelect { value, index } = self.design.expression(base).kind {
            if !matches!(self.design.expression(value).ty, VirType::FixedArray { .. }) {
                break;
            }
            if !matches!(
                self.element_index(index, Some(state)),
                ElementIndex::Fixed(Some(_))
            ) {
                return false;
            }
            base = value;
        }
        true
    }

    pub(super) fn pure_storage_rhs(&mut self, id: ExprId) -> Result<Logic> {
        if !self.expression_effects(id)?.writes.is_empty() {
            return Err(unsupported(
                "side effects in a storage driver or initializer",
            ));
        }
        self.storage_expr(
            id,
            &mut SymState::default(),
            ExecutionContext::Combinational,
        )
    }
    pub(super) fn storage_expr(
        &mut self,
        id: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        if self.design.expression(id).ty.is_unpacked_storage() {
            self.aggregate_snapshot(id, state, context)
        } else {
            self.eval_expr(id, state, context)
        }
    }

    pub(super) fn check_storage_assignment(&self, dest: &VirType, src: ExprId) -> Result<()> {
        let actual = &self.design.expression(src).ty;
        if (dest.is_unpacked_storage() || actual.is_unpacked_storage())
            && !compatible_storage_types(dest, actual)?
        {
            return Err(unsupported("incompatible unpacked storage assignment"));
        }
        Ok(())
    }

    /// Only the storage / element-selection paths may unwrap an aggregate.
    /// In particular this does not enable integer operations or casts on arrays.
    pub(super) fn aggregate_snapshot(
        &mut self,
        id: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let expr = self.design.expression(id);
        match &expr.kind {
            ExprKind::SampledValue(sampled) => self.sampled_value(id, sampled, state, context),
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
            ),
            ExprKind::Cast {
                kind: ConversionKind::Implicit | ConversionKind::Explicit,
                value,
                ..
            } if compatible_storage_types(&expr.ty, &self.design.expression(*value).ty)? => {
                let v = self.storage_expr(*value, state, context)?;
                cast_storage(&mut self.formula, v, &expr.ty)
            }
            ExprKind::Member { value, field } => self.member_value(*value, *field, state, context),
            ExprKind::AssignmentPattern(parts) => {
                self.assignment_pattern(&expr.ty, parts, state, context)
            }
            ExprKind::Signal(id) => self.signal(*id, state, context),
            ExprKind::Call {
                function,
                arguments,
            } => self.function_call(*function, arguments, state, context),
            ExprKind::Variable(id) if self.observations.contains_key(id) => {
                self.proof_observation(*id)
            }
            ExprKind::Variable(id) => state
                .locals
                .get(id)
                .cloned()
                .ok_or_else(|| unsupported("unbound aggregate local")),
            ExprKind::ElementSelect { value, index } => {
                let value = self.element(*value, *index, state, context)?;
                cast_storage(&mut self.formula, value, &expr.ty)
            }
            ExprKind::ArrayConstant(items) => {
                self.assignment_pattern(&expr.ty, items, state, context)
            }
            _ => Err(unsupported("unsupported unpacked storage expression")),
        }
    }

    pub(super) fn member_value(
        &mut self,
        value: ExprId,
        field: u32,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let member = self
            .design
            .expression(value)
            .ty
            .record_field(field)
            .ok_or_else(|| unsupported("invalid record member"))?;
        let bits = self.read_bits(
            value,
            packed_writes::BitRange {
                low: member.offset,
                width: storage_shape(&member.ty)?.0,
            },
            state,
            context,
        )?;
        cast_storage(&mut self.formula, bits, &member.ty)
    }

    pub(super) fn assignment_pattern(
        &mut self,
        ty: &VirType,
        parts: &[ExprId],
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        storage_shape(ty)?;
        let elements = pattern_elements(ty)?;
        if elements.len() != parts.len() {
            return Err(unsupported("incomplete assignment pattern"));
        }
        let layout = matches!(ty, VirType::FixedArray { .. })
            .then(|| ArrayLayout::new(ty))
            .transpose()?;
        let mut acc = layout.as_ref().map(|l| l.default(&mut self.formula, false));
        for (i, (element, &part)) in elements.zip(parts).enumerate() {
            // Slang can duplicate default setters; don't invent an evaluation order.
            let effects = self.expression_effects(part)?;
            if !effects.writes.is_empty() || effects.nondeterministic {
                return Err(unsupported("side effects in assignment pattern"));
            }
            self.check_storage_assignment(element, part)?;
            let v = self.storage_expr(part, state, context)?;
            let v = cast_storage(&mut self.formula, v, element)?;
            if let Some(l) = &layout {
                let mut array = acc.take().unwrap();
                if matches!(element, VirType::FixedArray { .. }) {
                    let inner = ArrayLayout::new(element)?;
                    for j in 0..inner.count() {
                        let k = inner.key(&mut self.formula, j);
                        let word = inner.select(&mut self.formula, &v, k);
                        let k = l.key(&mut self.formula, i as u32 * inner.count() + j);
                        array = l.store(&mut self.formula, array, k, word);
                    }
                } else {
                    let k = l.key(&mut self.formula, i as u32);
                    array = l.store(&mut self.formula, array, k, v);
                }
                acc = Some(array);
                continue;
            }
            acc = Some(match acc {
                Some(high) => self.formula.logic_concat(high, v),
                None => v,
            });
        }
        let value = acc.ok_or_else(|| unsupported("empty assignment pattern"))?;
        Ok(Logic {
            signed: storage_shape(ty)?.1,
            ..value
        })
    }
}
