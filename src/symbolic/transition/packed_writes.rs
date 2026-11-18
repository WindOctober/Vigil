//! Packed lvalues are views into whole storage; updates retain their guards and
//! untouched bits. No persistent per-bit objects or independent bit states.
use super::*;
use crate::symbolic::state::StorageId;

#[derive(Clone, Copy)]
pub(super) struct BitRange {
    pub low: u32,
    pub width: u32,
}

impl BitRange {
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
        let mut value = self.value.clone();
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
        f.logic_ite(self.guard.clone(), value, old)
    }
}

struct Piece {
    root: StorageId,
    low: u32,
    source: u32,
    width: u32,
    // A concatenation can target a two-state field in a four-state root.
    four_state: bool,
    guard: BoolTerm,
}

struct Place {
    ty: VirType,
    pieces: Vec<Piece>,
}

impl Builder<'_> {
    fn root_type(&self, root: StorageId) -> &VirType {
        match root {
            StorageId::Signal(id) => &self.design.signal(id).ty,
            StorageId::Variable(id) => &self.design.variable(id).ty,
        }
    }

    fn packed_element(&self, ty: &VirType) -> Result<VirType> {
        Ok(match ty {
            VirType::PackedArray { element, .. } => *element.clone(),
            VirType::Integral { four_state, .. } | VirType::PackedStruct { four_state, .. } => {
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
        windows: Vec<(i64, BoolTerm)>,
    ) -> Result<Place> {
        let (bits, _, four_state) = shape(&ty)?;
        let width = i64::from(bits);
        let mut pieces = Vec::new();
        for (low, guard) in windows {
            for part in &base.pieces {
                let start = low.max(i64::from(part.source));
                let end = (low + width).min(i64::from(part.source) + i64::from(part.width));
                if start < end {
                    pieces.push(Piece {
                        root: part.root,
                        low: part.low + (start - i64::from(part.source)) as u32,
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
    fn indices(
        &mut self,
        index: ExprId,
        min: i64,
        max: i64,
        state: Option<&mut SymState>,
        context: ExecutionContext,
    ) -> Result<Vec<(i64, BoolTerm)>> {
        if let Ok(value) = self.constant_integer(index) {
            return Ok(vec![(value, self.formula.boolean(true))]);
        }
        if max - min > 4095 {
            return Err(unsupported(
                "dynamic write selection exceeds symbolic resource limit",
            ));
        }
        let value = state
            .map(|state| self.eval_expr(index, state, context))
            .transpose()?;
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
            if width > 64 && i < 0 {
                return Err(unsupported("wide negative dynamic write index"));
            }
            let guard = if let Some(value) = &value {
                let expected = self.formula.logic_known(width, i as u64, signed);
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
            LValue::PackedMember { value, field } => {
                let base = self.place(value, state, context)?;
                let member = base
                    .ty
                    .packed_field(*field)
                    .ok_or_else(|| unsupported("invalid packed member lvalue"))?;
                let offset = i64::from(member.offset);
                let ty = member.ty.clone();
                let guard = self.formula.boolean(true);
                self.select_place(base, ty, vec![(offset, guard)])
            }
            LValue::ElementSelect { value, index } => {
                let base = self.place(value, state.as_deref_mut(), context)?;
                let (range, stride) = self.packed_dimension(&base.ty)?;
                let ty = self.packed_element(&base.ty)?;
                let indices = self.indices(
                    *index,
                    i64::from(range.left.min(range.right)),
                    i64::from(range.left.max(range.right)),
                    state,
                    context,
                )?;
                let windows = indices
                    .into_iter()
                    .map(|(i, guard)| {
                        let offset = if range.left >= range.right {
                            i - i64::from(range.right)
                        } else {
                            i64::from(range.right) - i
                        };
                        (offset * i64::from(stride), guard)
                    })
                    .collect();
                self.select_place(base, ty, windows)
            }
            LValue::RangeSelect { value, selection } => {
                let base = self.place(value, state.as_deref_mut(), context)?;
                let (range, stride) = self.packed_dimension(&base.ty)?;
                let right = self.constant_integer(selection.right)?;
                let descending = range.left >= range.right;
                let bounds = |index: i64| match selection.kind {
                    RangeSelectionKind::Simple => (index, right),
                    RangeSelectionKind::IndexedUp if descending => (index + right - 1, index),
                    RangeSelectionKind::IndexedUp => (index, index + right - 1),
                    RangeSelectionKind::IndexedDown if descending => (index, index - right + 1),
                    RangeSelectionKind::IndexedDown => (index - right + 1, index),
                };
                if selection.kind != RangeSelectionKind::Simple && right <= 0 {
                    return Err(unsupported("nonpositive indexed write width"));
                }
                let constant = self.constant_integer(selection.left).ok();
                if selection.kind == RangeSelectionKind::Simple && constant.is_none() {
                    return Err(unsupported("nonconstant simple write range"));
                }
                let representative =
                    constant.unwrap_or(if selection.kind == RangeSelectionKind::IndexedUp {
                        i64::from(range.left.min(range.right))
                    } else {
                        i64::from(range.left.max(range.right))
                    });
                let (left, last) = bounds(representative);
                let ty = VirType::PackedArray {
                    element: Box::new(self.packed_element(&base.ty)?),
                    range: IndexRange {
                        left: i32::try_from(left)
                            .map_err(|_| unsupported("oversized write range"))?,
                        right: i32::try_from(last)
                            .map_err(|_| unsupported("oversized write range"))?,
                    },
                    signed: false,
                };
                shape(&ty)?;
                let extension = if selection.kind == RangeSelectionKind::Simple {
                    0
                } else {
                    right - 1
                };
                let indices = self.indices(
                    selection.left,
                    i64::from(range.left.min(range.right)) - extension,
                    i64::from(range.left.max(range.right)) + extension,
                    state,
                    context,
                )?;
                let windows = indices
                    .into_iter()
                    .map(|(index, guard)| {
                        let (_, last) = bounds(index);
                        let offset = if descending {
                            last - i64::from(range.right)
                        } else {
                            i64::from(range.right) - last
                        };
                        (offset * i64::from(stride), guard)
                    })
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
                    if place.pieces.iter().any(|part| {
                        pieces.iter().any(|previous| {
                            part.root == previous.root
                                && (BitRange {
                                    low: part.low,
                                    width: part.width,
                                })
                                .overlaps(BitRange {
                                    low: previous.low,
                                    width: previous.width,
                                })
                        })
                    }) {
                        return Err(unsupported("overlapping concatenation write targets"));
                    }
                    for mut piece in place.pieces {
                        piece.source += width;
                        pieces.push(piece);
                    }
                    width = width
                        .checked_add(w)
                        .ok_or_else(|| unsupported("write width overflow"))?;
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
        let (width, _, four_state) = shape(&ty)?;
        Ok(Place {
            ty,
            pieces: vec![Piece {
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
        regions: &mut BTreeMap<SignalId, Vec<BitRange>>,
    ) -> Result<()> {
        for target in self.statement_effects(id)?.targets {
            let mut roots = Vec::new();
            target.collect_signals(&mut roots);
            for root in roots {
                regions.entry(root).or_default();
            }
            for piece in self
                .place(&target, None, ExecutionContext::Combinational)?
                .pieces
            {
                if let StorageId::Signal(id) = piece.root {
                    regions.entry(id).or_default().push(BitRange {
                        low: piece.low,
                        width: piece.width,
                    });
                }
            }
        }
        Ok(())
    }

    fn store_place(
        &mut self,
        place: Place,
        value: Logic,
        kind: AssignmentKind,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let value = self.formula.cast_logic(value, &place.ty)?;
        for piece in place.pieces {
            let ty = self.root_type(piece.root).clone();
            let (width, signed, _) = shape(&ty)?;
            let selected = self.formula.logic_extract(
                value.clone(),
                piece.source + piece.width - 1,
                piece.source,
            );
            let selected_ty = VirType::Integral {
                width: BitWidth(piece.width),
                signed: false,
                four_state: piece.four_state,
            };
            let selected = self.formula.cast_logic(selected, &selected_ty)?;
            let write = PackedWrite {
                low: piece.low,
                value: selected,
                guard: piece.guard,
            };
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
                    if context == ExecutionContext::Clocked && kind == AssignmentKind::Nonblocking {
                        state.pending.entry(id).or_default().push(write);
                    } else if kind == AssignmentKind::Blocking {
                        let old = state
                            .signals
                            .get(&id)
                            .cloned()
                            .unwrap_or_else(|| self.formula.logic_x(width, signed));
                        state
                            .signals
                            .insert(id, write.apply(&mut self.formula, old));
                        let old_mask = state
                            .assigned
                            .get(&id)
                            .cloned()
                            .unwrap_or_else(|| self.formula.bits(width, 0));
                        let mask = self.formula.binary_literal(
                            (0..width)
                                .rev()
                                .map(|bit| {
                                    if bit >= piece.low && bit < piece.low + piece.width {
                                        '1'
                                    } else {
                                        '0'
                                    }
                                })
                                .collect(),
                        );
                        let full = self.formula.ones(width);
                        let combined = if mask == full || old_mask == full {
                            full
                        } else {
                            self.formula.bv("bvor", old_mask.clone(), mask)
                        };
                        let mask = self.formula.ite(write.guard, combined, old_mask);
                        state.assigned.insert(id, mask);
                        if context == ExecutionContext::Clocked {
                            self.clocked_access
                                .as_mut()
                                .unwrap()
                                .blocking_writes
                                .insert(id);
                        }
                    } else {
                        return Err(unsupported("combinational writes must be blocking"));
                    }
                }
                StorageId::Variable(id) => {
                    let variable = self.design.variable(id);
                    if kind != AssignmentKind::Blocking
                        || variable.lifetime != VariableLifetime::Automatic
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
                    state.locals.insert(id, write.apply(&mut self.formula, old));
                }
            }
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
            let value = match part.root {
                StorageId::Signal(id) => self.signal(id, state, context)?,
                StorageId::Variable(id) => state
                    .locals
                    .get(&id)
                    .cloned()
                    .ok_or_else(|| unsupported("read of unbound automatic local"))?,
            };
            let value = self
                .formula
                .logic_extract(value, part.low + part.width - 1, part.low);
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
                guard: part.guard.clone(),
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
        if a.timing.is_some()
            || (a.kind == AssignmentKind::Nonblocking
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
        if a.op.is_some() {
            let rhs = self.expression_effects(a.value)?;
            let mut roots = BTreeSet::new();
            Self::target_roots(&a.target, &mut roots);
            if !rhs.writes.is_disjoint(&roots) {
                return Err(unsupported("order-dependent compound assignment"));
            }
        }
        let mut value = self.eval_expr(a.value, state, context)?;
        let place = self.place(&a.target, Some(state), context)?;
        if let Some(op) = a.op {
            let previous = self.read_place(&place, state, context)?;
            let op = match op {
                CompoundAssignmentOp::Add => BinaryOp::Add,
                CompoundAssignmentOp::Subtract => BinaryOp::Subtract,
                CompoundAssignmentOp::Multiply => BinaryOp::Multiply,
                CompoundAssignmentOp::Divide => BinaryOp::Divide,
                CompoundAssignmentOp::Modulo => BinaryOp::Modulo,
                CompoundAssignmentOp::BitAnd => BinaryOp::BitAnd,
                CompoundAssignmentOp::BitOr => BinaryOp::BitOr,
                CompoundAssignmentOp::BitXor => BinaryOp::BitXor,
                CompoundAssignmentOp::LogicalShiftLeft => BinaryOp::LogicalShiftLeft,
                CompoundAssignmentOp::LogicalShiftRight => BinaryOp::LogicalShiftRight,
                CompoundAssignmentOp::ArithmeticShiftLeft => BinaryOp::ArithmeticShiftLeft,
                CompoundAssignmentOp::ArithmeticShiftRight => BinaryOp::ArithmeticShiftRight,
            };
            value = self.formula.binary_logic(op, previous, value)?;
        }
        self.store_place(place, value, a.kind, state, context)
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
