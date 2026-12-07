//! Packed lvalues are views into whole storage; updates retain their guards and
//! untouched bits. No persistent per-bit objects or independent bit states.
use super::*;
use crate::symbolic::state::StorageId;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct BitRange {
    pub low: u32,
    pub width: u32,
}

impl BitRange {
    pub fn intersection(self, other: Self) -> Option<Self> {
        let low = self.low.max(other.low);
        let end = (self.low + self.width).min(other.low + other.width);
        (low < end).then(|| Self {
            low,
            width: end - low,
        })
    }

    pub fn overlaps(self, other: Self) -> bool {
        self.low < other.low + other.width && other.low < self.low + self.width
    }
}

#[derive(Clone, Eq, PartialEq)]
pub(super) struct PackedWrite {
    pub low: u32,
    pub value: Logic,
    pub guard: BoolTerm,
}

impl PackedWrite {
    pub fn apply(&self, f: &mut Formula, old: Logic) -> Logic {
        if self.low == 0 && self.value.width == old.width {
            let mut v = self.value.clone();
            v.signed = old.signed;
            return f.logic_ite(self.guard.clone(), v, old);
        }
        let mut lane = self.value.clone();
        lane.signed = false;
        let prior = f.logic_extract(old.clone(), self.low + lane.width - 1, self.low);
        let mut value = f.logic_ite(self.guard.clone(), lane, prior);
        if self.low > 0 {
            let low = f.logic_extract(old.clone(), self.low - 1, 0);
            value = f.logic_concat(value, low);
        }
        let end = self.low + self.value.width;
        if end < old.width {
            let high = f.logic_extract(old.clone(), old.width - 1, end);
            value = f.logic_concat(high, value);
        }
        value.signed = old.signed;
        value
    }
}

struct Piece {
    address: Option<Address>,
    dynamic_region: bool,
    coords: Vec<u32>,
    root: StorageId,
    low: u32,
    source: u32,
    width: u32,
    // A concatenation can target a two-state field in a four-state root.
    four_state: bool,
    guard: BoolTerm,
}

impl Piece {
    fn overlaps(&self, other: &Self) -> bool {
        use crate::symbolic::formula::Node;
        if self.root != other.root
            || (!self.dynamic_region
                && !other.dynamic_region
                && !(self.coords.starts_with(&other.coords)
                    || other.coords.starts_with(&self.coords)))
        {
            return false;
        }
        if let (Some(a), Some(b)) = (&self.address, &other.address)
            && matches!(
                (a.key.node(), b.key.node()),
                (Node::Bits(x), Node::Bits(y)) if x.len() == y.len() && x != y
            )
        {
            return false;
        }
        self.span().overlaps(other.span())
    }
    fn span(&self) -> BitRange {
        BitRange {
            low: self.low,
            width: self.width,
        }
    }
    fn region(&self, ty: &VirType) -> WriteRegion {
        let span = self.span();
        if !matches!(ty, VirType::FixedArray { .. }) {
            WriteRegion::Bits(span)
        } else if self.dynamic_region || self.coords.is_empty() {
            WriteRegion::Whole
        } else {
            WriteRegion::Element {
                coords: self.coords.clone(),
                span,
            }
        }
    }
}

struct Place {
    ty: VirType,
    pieces: Vec<Piece>,
}

impl Place {
    // Whole-array ownership is not narrowed by packed suffixes.
    fn owned_view(mut self, ty: VirType) -> Result<Self> {
        let width = storage_shape(&ty)?.0;
        for p in &mut self.pieces {
            p.width = width;
        }
        self.ty = ty;
        Ok(self)
    }
}

/// Packed windows use the same bit coordinates for reads and writes, including
/// windows that extend past either end of the declaration.
pub(super) struct PackedSelection {
    pub(super) range: IndexRange,
    pub(super) stride: u32,
    kind: RangeSelectionKind,
    right: i64,
    pub start: Result<i64>,
}

impl PackedSelection {
    fn bounds(&self, index: i64) -> (i128, i128) {
        let i = i128::from(index);
        let right = i128::from(self.right);
        let desc = self.range.left >= self.range.right;
        match self.kind {
            RangeSelectionKind::Simple => (i, right),
            RangeSelectionKind::IndexedUp if desc => (i + right - 1, i),
            RangeSelectionKind::IndexedUp => (i, i + right - 1),
            RangeSelectionKind::IndexedDown if desc => (i, i - right + 1),
            RangeSelectionKind::IndexedDown => (i - right + 1, i),
        }
    }

    pub fn low(&self, index: i64) -> i128 {
        let last = self.bounds(index).1;
        let offset = last - i128::from(self.range.right);
        (if self.range.left >= self.range.right {
            offset
        } else {
            -offset
        }) * i128::from(self.stride)
    }

    pub fn candidates(&self) -> (i64, i64) {
        let min = i64::from(self.range.left.min(self.range.right));
        let max = i64::from(self.range.left.max(self.range.right));
        match self.kind {
            RangeSelectionKind::IndexedUp => (min - (self.right - 1), max),
            RangeSelectionKind::IndexedDown => (min, max + (self.right - 1)),
            RangeSelectionKind::Simple => (min, max),
        }
    }

    fn result_range(&self) -> Result<IndexRange> {
        let representative = self.start.as_ref().copied().unwrap_or_else(|_| {
            if self.kind == RangeSelectionKind::IndexedUp {
                i64::from(self.range.left.min(self.range.right))
            } else {
                i64::from(self.range.left.max(self.range.right))
            }
        });
        let (left, right) = self.bounds(representative);
        let bound = |i| i32::try_from(i).map_err(|_| unsupported("oversized write range"));
        Ok(IndexRange {
            left: bound(left)?,
            right: bound(right)?,
        })
    }
}

impl Builder<'_> {
    pub(super) fn packed_selection(
        &self,
        base: &VirType,
        selection: &RangeSelection,
        state: Option<&SymState>,
    ) -> Result<PackedSelection> {
        let (range, stride) = self.packed_dimension(base)?;
        let right = self.constant_integer(selection.right)?;
        let start = if selection.kind == RangeSelectionKind::Simple {
            let left = self.constant_integer(selection.left)?;
            if (range.left >= range.right && left < right)
                || (range.left < range.right && left > right)
            {
                return Err(unsupported("reversed part select"));
            }
            Ok(left)
        } else {
            if right <= 0 || right > i64::from(u32::MAX / stride) {
                return Err(unsupported("invalid indexed range width"));
            }
            self.integer_in(selection.left, state)
        };
        Ok(PackedSelection {
            range,
            stride,
            kind: selection.kind,
            right,
            start,
        })
    }

    /// A continuous driver owns a fixed span, not the union of the locations a
    /// dynamic procedural selector could write. Reuse the procedural layout only
    /// after establishing that each selector is a known elaborated constant.
    pub(super) fn continuous_destinations(
        &mut self,
        assignment: ContinuousAssignId,
        target: &LValue,
        value: ExprId,
    ) -> Result<Vec<(SignalId, ContinuousPiece)>> {
        let mut selectors = Vec::new();
        Self::lvalue_selectors(target, &mut selectors);
        for index in selectors {
            i32::try_from(self.constant_integer(index)?)
                .map_err(|_| unsupported("continuous selector outside packed index range"))?;
        }
        let place = self.place(target, None, ExecutionContext::Combinational)?;
        self.check_storage_assignment(&place.ty, value)?;
        let width = storage_shape(&place.ty)?.0;
        let ty = std::sync::Arc::new(place.ty);
        let shared_rhs = (place.pieces.len() > 1).then_some(assignment);
        let mut destinations = Vec::with_capacity(place.pieces.len());
        let mut cursor = 0;
        // `place` lays out concatenations from the least significant bit up.
        // Static drivers must cover the entire assignment value without clipping.
        for p in place.pieces {
            let StorageId::Signal(id) = p.root else {
                return Err(unsupported("continuous target must be a signal"));
            };
            if p.source != cursor {
                break;
            }
            cursor += p.width;
            destinations.push((
                id,
                ContinuousPiece {
                    value,
                    assignment_ty: ty.clone(),
                    shared_rhs,
                    source_low: p.source,
                    dest: p
                        .region(self.root_type(p.root))
                        .projection(self.root_type(p.root))?,
                    four_state: p.four_state,
                },
            ));
        }
        if cursor != width {
            return Err(unsupported(
                "continuous target must select an in-bounds packed signal span",
            ));
        }
        Ok(destinations)
    }

    fn root_type(&self, root: StorageId) -> &VirType {
        match root {
            StorageId::Signal(id) => &self.design.signal(id).ty,
            StorageId::Variable(id) => &self.design.variable(id).ty,
        }
    }

    fn packed_element(&self, ty: &VirType) -> Result<VirType> {
        Ok(match ty {
            VirType::PackedArray { element, .. } => *element.clone(),
            VirType::Integral { four_state, .. } | VirType::PackedAggregate { four_state, .. } => {
                VirType::Integral {
                    width: BitWidth(1),
                    signed: false,
                    four_state: *four_state,
                }
            }
            _ => {
                return Err(unsupported(
                    "partial writes require packed integral storage",
                ));
            }
        })
    }

    fn select_place(
        &mut self,
        base: Place,
        ty: VirType,
        windows: Vec<(i128, BoolTerm)>,
    ) -> Result<Place> {
        let (bits, _, four_state) = storage_shape(&ty)?;
        let width = i128::from(bits);
        let mut pieces = Vec::new();
        for (low, guard) in windows {
            for part in &base.pieces {
                let start = low.max(i128::from(part.source));
                let end = (low + width).min(i128::from(part.source) + i128::from(part.width));
                if start < end {
                    pieces.push(Piece {
                        root: part.root,
                        address: part.address.clone(),
                        dynamic_region: part.dynamic_region,
                        coords: part.coords.clone(),
                        low: part.low + (start - i128::from(part.source)) as u32,
                        source: (start - low) as u32,
                        width: (end - start) as u32,
                        four_state: four_state && part.four_state,
                        guard: self.formula.and(guard.clone(), part.guard.clone()),
                    });
                }
            }
        }
        Ok(Place { ty, pieces })
    }

    // Index matching is exact (including signed bounds); X/Z matches no index.
    // Analysis uses all possible indices, conservatively detecting write overlap.
    pub(super) fn indices(
        &mut self,
        index: ExprId,
        min: i64,
        max: i64,
        state: Option<&mut SymState>,
        context: ExecutionContext,
    ) -> Result<Vec<(i64, BoolTerm)>> {
        if let Ok(value) = self.integer_in(index, state.as_deref()) {
            return Ok(vec![(value, self.formula.boolean(true))]);
        }
        let value = state
            .map(|state| self.eval_expr(index, state, context))
            .transpose()?;
        self.index_choices(index, min, max, value.as_ref())
    }

    pub(super) fn index_choices(
        &mut self,
        index: ExprId,
        min: i64,
        max: i64,
        value: Option<&Logic>,
    ) -> Result<Vec<(i64, BoolTerm)>> {
        // An expression like `j - 1` can become concrete only in the loop
        // frame. Use that single evaluated address for both reads and writes.
        if let Some(arrays::ElementIndex::Fixed(address)) =
            value.map(arrays::ElementIndex::evaluated)
        {
            return Ok(address
                .filter(|i| (min..=max).contains(i))
                .map(|i| (i, self.formula.boolean(true)))
                .into_iter()
                .collect());
        }
        if max - min > 4095 {
            return Err(unsupported(
                "dynamic write selection exceeds symbolic resource limit",
            ));
        }
        let (width, signed, _) = shape(&self.design.expression(index).ty)?;
        let mut indices = Vec::new();
        for i in min..=max {
            if width < 64 {
                let (lo, hi) = if signed {
                    (-(1i128 << (width - 1)), (1i128 << (width - 1)) - 1)
                } else {
                    (0, (1i128 << width) - 1)
                };
                if i128::from(i) < lo || i128::from(i) > hi {
                    continue;
                }
            } else if !signed && i < 0 {
                continue;
            }
            let guard = if let Some(value) = value {
                let mut expected = self.formula.logic_known(width, i as u64, signed);
                if i < 0 && width > 64 {
                    let low = self.formula.bits(64, i as u64);
                    expected.payload = self.formula.resize(low, width, true);
                }
                self.formula.same_value(value.clone(), expected)
            } else {
                self.formula.boolean(true)
            };
            indices.push((i, guard));
        }
        Ok(indices)
    }

    fn place(
        &mut self,
        target: &LValue,
        mut state: Option<&mut SymState>,
        context: ExecutionContext,
    ) -> Result<Place> {
        let mut selectors = Vec::new();
        Self::lvalue_selectors(target, &mut selectors);
        self.unordered_operands(&selectors)?;
        match target {
            LValue::Signal(id) => self.root_place(StorageId::Signal(*id)),
            LValue::Variable(id) => self.root_place(StorageId::Variable(*id)),
            LValue::Member { value, field } => {
                let base = self.place(value, state, context)?;
                let member = base
                    .ty
                    .record_field(*field)
                    .ok_or_else(|| unsupported("invalid record member lvalue"))?;
                let offset = i128::from(member.offset);
                let ty = member.ty.clone();
                let guard = self.formula.boolean(true);
                self.select_place(base, ty, vec![(offset, guard)])
            }
            LValue::ElementSelect { value, index } => {
                let base = self.place(value, state.as_deref_mut(), context)?;
                if let VirType::FixedArray { range, element } = &base.ty {
                    let ty = *element.clone();
                    let width = storage_shape(&ty)?.0;
                    if let Some(st) = state {
                        let v = self.eval_expr(*index, st, context)?;
                        let (offset, valid) = ArrayLayout::address(&mut self.formula, *range, v);
                        let mut pieces = base.pieces;
                        for p in &mut pieces {
                            p.address = Some(match &p.address {
                                Some(a) => Address {
                                    layout: a.layout.clone(),
                                    key: self.formula.concat(a.key.clone(), offset.clone()),
                                    valid: self.formula.and(a.valid.clone(), valid.clone()),
                                },
                                None => Address {
                                    layout: std::sync::Arc::new(ArrayLayout::new(&base.ty)?),
                                    key: offset.clone(),
                                    valid: valid.clone(),
                                },
                            });
                            p.width = width;
                        }
                        return Ok(Place { ty, pieces });
                    }
                    let mut pieces = base.pieces;
                    match self.element_index(*index, None) {
                        arrays::ElementIndex::Fixed(Some(i))
                            if Self::offset(*range, i).is_some() =>
                        {
                            let off = i.abs_diff(i64::from(range.left)) as u32;
                            for p in &mut pieces {
                                p.coords.push(off);
                                p.width = width;
                            }
                        }
                        arrays::ElementIndex::Fixed(_) => pieces.clear(),
                        arrays::ElementIndex::Symbolic => {
                            for p in &mut pieces {
                                p.dynamic_region = true;
                                p.width = width;
                            }
                        }
                    }
                    return Ok(Place { ty, pieces });
                }
                let address = self.element_index(*index, state.as_deref());
                let (range, stride) = self.packed_dimension(&base.ty)?;
                let ty = self.packed_element(&base.ty)?;
                if state.is_none() && base.pieces.iter().all(|p| p.dynamic_region) {
                    return base.owned_view(ty);
                }
                let min = i64::from(range.left.min(range.right));
                let max = i64::from(range.left.max(range.right));
                let indices = match address {
                    arrays::ElementIndex::Fixed(Some(i)) if (min..=max).contains(&i) => {
                        vec![(i, self.formula.boolean(true))]
                    }
                    arrays::ElementIndex::Fixed(_) => Vec::new(),
                    arrays::ElementIndex::Symbolic => {
                        self.indices(*index, min, max, state, context)?
                    }
                };
                let windows = indices
                    .into_iter()
                    .map(|(i, guard)| {
                        let offset = if range.left >= range.right {
                            i - i64::from(range.right)
                        } else {
                            i64::from(range.right) - i
                        };
                        (i128::from(offset) * i128::from(stride), guard)
                    })
                    .collect();
                self.select_place(base, ty, windows)
            }
            LValue::RangeSelect { value, selection } => {
                let base = self.place(value, state.as_deref_mut(), context)?;
                let layout = self.packed_selection(&base.ty, selection, None)?;
                let ty = VirType::PackedArray {
                    element: Box::new(self.packed_element(&base.ty)?),
                    range: layout.result_range()?,
                    signed: false,
                };
                if state.is_none() && base.pieces.iter().all(|p| p.dynamic_region) {
                    return base.owned_view(ty);
                }
                let (min, max) = layout.candidates();
                let windows = self
                    .indices(selection.left, min, max, state, context)?
                    .into_iter()
                    .map(|(i, guard)| (layout.low(i), guard))
                    .collect();
                self.select_place(base, ty, windows)
            }
            LValue::Concat(parts) => {
                let mut width = 0u32;
                let mut four_state = false;
                let mut pieces: Vec<Piece> = Vec::new();
                for part in parts.iter().rev() {
                    let place = self.place(part, state.as_deref_mut(), context)?;
                    let (w, _, four) = shape(&place.ty)?;
                    if place
                        .pieces
                        .iter()
                        .any(|p| pieces.iter().any(|q| p.overlaps(q)))
                    {
                        return Err(unsupported("overlapping concatenation write targets"));
                    }
                    let next_width = width
                        .checked_add(w)
                        .ok_or_else(|| unsupported("write width overflow"))?;
                    for mut piece in place.pieces {
                        piece.source += width;
                        pieces.push(piece);
                    }
                    width = next_width;
                    four_state |= four;
                }
                Ok(Place {
                    ty: VirType::Integral {
                        width: BitWidth::new(width).map_err(|e| unsupported(e.to_string()))?,
                        signed: false,
                        four_state,
                    },
                    pieces,
                })
            }
            _ => Err(unsupported(
                "streaming write targets require a packing model",
            )),
        }
    }

    fn root_place(&mut self, root: StorageId) -> Result<Place> {
        let ty = self.root_type(root).clone();
        let (width, _, four_state) = storage_shape(&ty)?;
        Ok(Place {
            ty,
            pieces: vec![Piece {
                address: None,
                dynamic_region: false,
                coords: vec![],
                root,
                low: 0,
                source: 0,
                width,
                four_state,
                guard: self.formula.boolean(true),
            }],
        })
    }

    pub(super) fn collect_write_regions(
        &mut self,
        id: StatementId,
        regions: &mut BTreeMap<SignalId, Vec<WriteRegion>>,
    ) -> Result<()> {
        for target in self.statement_effects(id)?.targets {
            let mut roots = Vec::new();
            target.collect_signals(&mut roots);
            if roots.is_empty() {
                continue;
            }
            for root in roots {
                regions.entry(root).or_default();
            }
            for piece in self
                .place(&target, None, ExecutionContext::Combinational)?
                .pieces
            {
                if let StorageId::Signal(id) = piece.root {
                    regions
                        .entry(id)
                        .or_default()
                        .push(piece.region(self.root_type(piece.root)));
                }
            }
        }
        Ok(())
    }

    pub fn projection_regions(
        &self,
        regions: &BTreeMap<SignalId, Vec<WriteRegion>>,
    ) -> Result<BTreeMap<SignalId, Vec<BitRange>>> {
        regions
            .iter()
            .map(|(&id, rs)| {
                Ok((
                    id,
                    rs.iter()
                        .map(|r| r.projection(&self.design.signal(id).ty))
                        .collect::<Result<_>>()?,
                ))
            })
            .collect()
    }
    fn store_place(
        &mut self,
        place: Place,
        value: Logic,
        kind: AssignmentKind,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let value = arrays::cast_storage(&mut self.formula, value, &place.ty)?;
        let mut observed = Vec::new();
        for piece in place.pieces {
            let ty = self.root_type(piece.root).clone();
            let (width, _, _) = storage_shape(&ty)?;
            let mut writes = Vec::new();
            if matches!(place.ty, VirType::FixedArray { .. }) {
                if let Some(prefix) = piece.address {
                    let sub = ArrayLayout::new(&place.ty)?;
                    for i in 0..sub.count() {
                        let lo = sub.key(&mut self.formula, i);
                        let value = sub.select(&mut self.formula, &value, lo.clone());
                        let key = self.formula.concat(prefix.key.clone(), lo);
                        writes.push(StorageWrite {
                            address: Some(Address {
                                key,
                                ..prefix.clone()
                            }),
                            packed: PackedWrite {
                                low: 0,
                                value,
                                guard: piece.guard.clone(),
                            },
                        });
                    }
                } else {
                    writes.push(StorageWrite {
                        address: None,
                        packed: PackedWrite {
                            low: 0,
                            value: value.clone(),
                            guard: piece.guard,
                        },
                    });
                }
            } else {
                let selected = self.formula.logic_extract(
                    value.clone(),
                    piece.source + piece.width - 1,
                    piece.source,
                );
                let selected = self.formula.cast_logic(
                    selected,
                    &VirType::Integral {
                        width: BitWidth(piece.width),
                        signed: false,
                        four_state: piece.four_state,
                    },
                )?;
                writes.push(StorageWrite {
                    address: piece.address,
                    packed: PackedWrite {
                        low: piece.low,
                        value: selected,
                        guard: piece.guard,
                    },
                });
            }
            for write in writes {
                match piece.root {
                    StorageId::Signal(id) => {
                        if !matches!(
                            self.design.signal(id).storage,
                            SignalStorage::Variable {
                                is_const: false,
                                ..
                            }
                        ) {
                            return Err(unsupported("procedural write to a net or const variable"));
                        }
                        if context == ExecutionContext::Clocked
                            && kind == AssignmentKind::Nonblocking
                        {
                            if self.observed_registers.contains(&id) {
                                observed.push((id, write.clone()));
                            }
                            state.pending.entry(id).or_default().push(write);
                        } else if kind == AssignmentKind::Blocking {
                            let old = state
                                .signals
                                .get(&id)
                                .cloned()
                                .map(Ok)
                                .unwrap_or_else(|| storage_default(&mut self.formula, &ty))?;
                            state.signals.insert(
                                id,
                                ArrayBatch::push(
                                    &mut self.formula,
                                    &mut state.batches,
                                    piece.root,
                                    old,
                                    &write,
                                ),
                            );
                            let zero = assigned_constant(&mut self.formula, &ty, false)?;
                            let old_mask = state
                                .assigned
                                .get(&id)
                                .cloned()
                                .unwrap_or_else(|| zero.clone());
                            if context == ExecutionContext::Clocked
                                && let Some(access) = &mut self.clocked_access
                            {
                                if old_mask != zero {
                                    access.repeated_writes.insert(id);
                                }
                                access.blocking_writes.insert(id);
                            }
                            let (combined, guard) = if let Some(a) = &write.address {
                                let prior = self.formula.select(old_mask.clone(), a.key.clone());
                                let mask = lane_mask(
                                    &mut self.formula,
                                    a.layout.elem_width,
                                    &write.packed,
                                );
                                let bits = self.formula.bv("bvor", prior, mask);
                                (
                                    self.formula.store(old_mask.clone(), a.key.clone(), bits),
                                    self.formula
                                        .and(a.valid.clone(), write.packed.guard.clone()),
                                )
                            } else if write.packed.value.width == width {
                                (
                                    assigned_constant(&mut self.formula, &ty, true)?,
                                    write.packed.guard.clone(),
                                )
                            } else {
                                let mask = lane_mask(&mut self.formula, width, &write.packed);
                                let full = self.formula.ones(width);
                                (
                                    if old_mask == full {
                                        full
                                    } else {
                                        self.formula.bv("bvor", old_mask.clone(), mask)
                                    },
                                    write.packed.guard.clone(),
                                )
                            };
                            let mask = self.formula.ite(guard, combined, old_mask);
                            state.assigned.insert(id, mask);
                        } else {
                            return Err(unsupported("combinational writes must be blocking"));
                        }
                    }
                    StorageId::Variable(id) => {
                        let variable = self.design.variable(id);
                        if kind != AssignmentKind::Blocking
                            || (variable.lifetime != VariableLifetime::Automatic
                                && !self.call_local(id))
                            || variable.is_const
                        {
                            return Err(unsupported(
                                "only blocking automatic-local writes are supported",
                            ));
                        }
                        let old = state
                            .locals
                            .get(&id)
                            .cloned()
                            .ok_or_else(|| unsupported("write to unbound automatic local"))?;
                        state.locals.insert(
                            id,
                            ArrayBatch::push(
                                &mut self.formula,
                                &mut state.batches,
                                piece.root,
                                old,
                                &write,
                            ),
                        );
                    }
                }
            }
        }
        if !observed.is_empty() {
            state.observed_nbas.push(commits::Commit {
                writes: observed,
                guard: self.formula.boolean(true),
            });
        }
        Ok(value)
    }
    fn read_place(
        &mut self,
        place: &Place,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let (width, signed, four) = shape(&place.ty)?;
        let mut result = if four {
            self.formula.logic_x(width, signed)
        } else {
            self.formula.logic_known(width, 0, signed)
        };
        for part in &place.pieces {
            let mut guard = part.guard.clone();
            let value = if let Some(a) = &part.address {
                let arr = match part.root {
                    StorageId::Signal(id) => self.signal(id, state, context)?,
                    StorageId::Variable(id) => state
                        .locals
                        .get(&id)
                        .cloned()
                        .ok_or_else(|| unsupported("unbound array local"))?,
                };
                let w = a.layout.select(&mut self.formula, &arr, a.key.clone());
                guard = self.formula.and(guard, a.valid.clone());
                self.formula
                    .logic_extract(w, part.low + part.width - 1, part.low)
            } else {
                match part.root {
                    StorageId::Signal(id) => self.signal_bits(
                        id,
                        BitRange {
                            low: part.low,
                            width: part.width,
                        },
                        state,
                        context,
                    )?,
                    StorageId::Variable(id) => {
                        let word = state
                            .locals
                            .get(&id)
                            .cloned()
                            .ok_or_else(|| unsupported("read of unbound automatic local"))?;
                        self.formula
                            .logic_extract(word, part.low + part.width - 1, part.low)
                    }
                }
            };
            let value = self.formula.cast_logic(
                value,
                &VirType::Integral {
                    width: BitWidth(part.width),
                    signed: false,
                    four_state: part.four_state,
                },
            )?;
            result = PackedWrite {
                low: part.source,
                value,
                guard,
            }
            .apply(&mut self.formula, result);
        }
        self.formula.cast_logic(result, &place.ty)
    }

    pub(super) fn assignment(
        &mut self,
        a: &AssignmentExpr,
        state: &mut SymState,
        context: ExecutionContext,
        statement: bool,
    ) -> Result<Logic> {
        if context == ExecutionContext::Initial && a.kind == AssignmentKind::Nonblocking {
            return Err(unsupported(
                "initial process nonblocking assignment requires time-zero scheduling",
            ));
        }
        // Only the certified single-leaf decoder publishes this driver. Its
        // settled value is computed here; Active uses the previous snapshot.
        let kind = if context == ExecutionContext::Combinational
            && statement
            && let LValue::Signal(id) = a.target
            && self.nba_decoders.contains(&id)
        {
            AssignmentKind::Blocking
        } else {
            a.kind
        };
        if a.timing.is_some()
            || (kind == AssignmentKind::Nonblocking
                && (!statement || context != ExecutionContext::Clocked))
        {
            return Err(unsupported(
                "timed or nonblocking assignment is not an executable value expression",
            ));
        }
        let mut operands = Vec::new();
        Self::lvalue_selectors(&a.target, &mut operands);
        operands.push(a.value);
        self.unordered_operands(&operands)?;
        // Compound operations also read the selected storage. A RHS that writes
        // that storage has unspecified ordering with the read-modify-write.
        if a.compound {
            let rhs = self.expression_effects(a.value)?;
            let mut roots = BTreeSet::new();
            Self::target_roots(&a.target, &mut roots);
            if !rhs.writes.is_disjoint(&roots) {
                return Err(unsupported("order-dependent compound assignment"));
            }
        }
        let place = self.place(&a.target, Some(state), context)?;
        self.check_storage_assignment(&place.ty, a.value)?;
        let value = if a.compound {
            let old = self.read_place(&place, state, context)?;
            let outer = self.lvalue_read.replace(old);
            let result = self.storage_expr(a.value, state, context);
            self.lvalue_read = outer;
            result?
        } else {
            self.storage_expr(a.value, state, context)?
        };
        self.store_place(place, value, kind, state, context)
    }

    pub(super) fn update_expr(
        &mut self,
        target: &LValue,
        decrement: bool,
        postfix: bool,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let place = self.place(target, Some(state), context)?;
        let old = self.read_place(&place, state, context)?;
        let one = self.formula.logic_known(old.width(), 1, old.signed());
        let value = self.formula.binary_logic(
            if decrement {
                BinaryOp::Subtract
            } else {
                BinaryOp::Add
            },
            old.clone(),
            one,
        )?;
        let new = self.store_place(place, value, AssignmentKind::Blocking, state, context)?;
        Ok(if postfix { old } else { new })
    }
}

fn lane_mask(f: &mut Formula, width: u32, w: &PackedWrite) -> Term {
    f.binary_literal(
        "0".repeat((width - w.low - w.value.width) as usize)
            + &"1".repeat(w.value.width as usize)
            + &"0".repeat(w.low as usize),
    )
}
pub(super) fn assigned_constant(f: &mut Formula, ty: &VirType, set: bool) -> Result<Term> {
    let layout = matches!(ty, VirType::FixedArray { .. })
        .then(|| ArrayLayout::new(ty))
        .transpose()?;
    let width = match &layout {
        Some(l) => l.elem_width,
        None => storage_shape(ty)?.0,
    };
    let bits = if set { f.ones(width) } else { f.bits(width, 0) };
    Ok(if let Some(l) = layout {
        f.const_array(l.index_width, bits)
    } else {
        bits
    })
}
