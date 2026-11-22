use super::*;

impl Builder<'_> {
    /// Pure observation: state-changing expressions are never evaluated and discarded.
    pub(super) fn pure_expr(
        &mut self,
        id: ExprId,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        if !self.expression_effects(id)?.writes.is_empty() {
            return Err(unsupported(
                "side effects are not allowed in a pure observation",
            ));
        }
        self.eval_expr(id, &mut state.clone(), context)
    }

    pub(super) fn eval_expr(
        &mut self,
        id: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let expr = self.design.expression(id);
        let result = match &expr.kind {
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
                if let Some((before, after)) = self.observations.get(id) {
                    return match self.sampling_frame {
                        Some(SamplingFrame::Before | SamplingFrame::Execution) => {
                            Ok(before.clone())
                        }
                        Some(SamplingFrame::After) => Ok(after.clone()),
                        None => Err(unsupported("proof observation outside a state predicate")),
                    };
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
            ExprKind::Binary { op, left, right } => {
                if matches!(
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
                    let mut evaluated = state.clone();
                    let b = self.eval_expr(*right, &mut evaluated, context)?;
                    *state = self.merge(skip, state.clone(), evaluated)?;
                    self.formula.binary_logic(*op, a, b)?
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
            } => {
                let c = self.eval_expr(*condition, state, context)?;
                let yes_guard = self.formula.is_true(c.clone());
                let negated = self.formula.unary_logic(UnaryOp::Not, c.clone())?;
                let no_guard = self.formula.is_true(negated);
                // With an ambiguous condition both operands execute. Reject conflicting
                // effects rather than choosing an unspecified order for that case.
                let known = self.formula.is_known(c.clone());
                if known != self.formula.boolean(true) {
                    self.unordered_operands(&[*when_true, *when_false])?;
                }
                let mut yes_state = state.clone();
                let a = self.eval_expr(*when_true, &mut yes_state, context)?;
                let mut before_no =
                    self.merge(no_guard.clone(), state.clone(), yes_state.clone())?;
                let b = self.eval_expr(*when_false, &mut before_no, context)?;
                *state = self.merge(yes_guard, yes_state, before_no)?;
                let (width, signed, _) = shape(&expr.ty)?;
                if a.width != width || b.width != width {
                    return Err(unsupported("unresolved conditional operand widths"));
                }
                self.formula
                    .conditional(c, Logic { signed, ..a }, Logic { signed, ..b })
            }
            // The shared result path checks the width and attaches Slang's signedness.
            // A signing conversion alone does not resize or coerce unknown bits.
            ExprKind::Cast {
                kind: ConversionKind::Signing,
                value,
                ..
            } => self.eval_expr(*value, state, context)?,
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
                let mut parts = parts.iter();
                let first = parts
                    .next()
                    .ok_or_else(|| unsupported("empty concatenation"))?;
                let mut value = self.eval_expr(*first, state, context)?;
                for part in parts {
                    let part = self.eval_expr(*part, state, context)?;
                    value = self.formula.logic_concat(value, part);
                }
                value
            }
            ExprKind::PackedPattern(parts) => {
                let VirType::PackedStruct { fields, .. } = &expr.ty else {
                    return Err(unsupported("assignment pattern requires a packed struct"));
                };
                if fields.len() != parts.len() {
                    return Err(unsupported("packed pattern does not cover the struct"));
                }
                let mut packed = None;
                for (field, &part) in fields.iter().zip(parts) {
                    // Default/type setters can occur more than once. Do not invent
                    // an evaluation order (or duplicate side effects) for such a pattern.
                    let v = self.pure_expr(part, state, context)?;
                    let v = self.formula.cast_logic(v, &field.ty)?;
                    packed = Some(match packed {
                        Some(high) => self.formula.logic_concat(high, v),
                        None => v,
                    });
                }
                packed.ok_or_else(|| unsupported("empty packed struct pattern"))?
            }
            ExprKind::Replication { count, value } => {
                let count = self.constant_integer(*count)?;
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
            ExprKind::PackedMember { value, field } => {
                let member = self
                    .design
                    .expression(*value)
                    .ty
                    .packed_field(*field)
                    .ok_or_else(|| unsupported("invalid packed member"))?;
                let a = self.eval_expr(*value, state, context)?;
                let width = shape(&member.ty)?.0;
                let end = member
                    .offset
                    .checked_add(width)
                    .filter(|&end| end <= a.width)
                    .ok_or_else(|| unsupported("packed member exceeds enclosing value"))?;
                let bits = self.formula.logic_extract(a, end - 1, member.offset);
                self.formula.cast_logic(bits, &member.ty)?
            }
            ExprKind::ElementSelect { value, index } => {
                self.element(*value, *index, state, context)?
            }
            ExprKind::RangeSelect { value, selection } => {
                let a = self.eval_expr(*value, state, context)?;
                let (range, element_width) =
                    self.packed_dimension(&self.design.expression(*value).ty)?;
                let left = self.constant_integer(selection.left)?;
                let right = self.constant_integer(selection.right)?;
                let (left, right) = match selection.kind {
                    RangeSelectionKind::Simple => (left, right),
                    RangeSelectionKind::IndexedUp if right > 0 => {
                        if range.left >= range.right {
                            (left + right - 1, left)
                        } else {
                            (left, left + right - 1)
                        }
                    }
                    RangeSelectionKind::IndexedDown if right > 0 => {
                        if range.left >= range.right {
                            (left, left - right + 1)
                        } else {
                            (left - right + 1, left)
                        }
                    }
                    _ => return Err(unsupported("invalid indexed range")),
                };
                let high = Self::offset(range, left)
                    .ok_or_else(|| unsupported("out-of-bounds part select"))?;
                let low = Self::offset(range, right)
                    .ok_or_else(|| unsupported("out-of-bounds part select"))?;
                if high < low {
                    return Err(unsupported("reversed part select"));
                }
                self.formula
                    .logic_extract(a, (high + 1) * element_width - 1, low * element_width)
            }
            ExprKind::IntegralCall { function, argument } => {
                let a = self.eval_expr(*argument, state, context)?;
                match function {
                    IntegralBuiltin::IsUnknown => {
                        let known = self.formula.is_known(a);
                        let unknown = self.formula.not(known);
                        self.formula.logic_from_bool(unknown)
                    }
                    IntegralBuiltin::CountOnes
                    | IntegralBuiltin::OneHot
                    | IntegralBuiltin::OneHot0 => {
                        let width = shape(&expr.ty)?.0.max(32);
                        let mut count = self.formula.logic_known(width, 0, false);
                        for i in 0..a.width {
                            let bit = self.formula.logic_extract(a.clone(), i, i);
                            let one = self.formula.is_true(bit);
                            let one = self.formula.logic_from_bool(one);
                            let one = self.formula.cast_logic(
                                one,
                                &VirType::Integral {
                                    width: BitWidth(width),
                                    signed: false,
                                    four_state: false,
                                },
                            )?;
                            count = self.formula.binary_logic(BinaryOp::Add, count, one)?;
                        }
                        if *function == IntegralBuiltin::CountOnes {
                            count
                        } else {
                            let one = self.formula.logic_known(width, 1, false);
                            self.formula.binary_logic(
                                if *function == IntegralBuiltin::OneHot {
                                    BinaryOp::Equal
                                } else {
                                    BinaryOp::LessEqual
                                },
                                count,
                                one,
                            )?
                        }
                    }
                    _ => return Err(unsupported("nonconstant $clog2 is not supported")),
                }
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

    pub(super) fn constant_integer(&self, id: ExprId) -> Result<i64> {
        let expr = self.design.expression(id);
        let (width, signed, _) = shape(&expr.ty)?;
        if width > 63 {
            return Err(unsupported("oversized selection/count constant"));
        }
        let value = match &expr.kind {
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
                let value_integer = i128::from(self.constant_integer(*value)?);
                if *kind == ConversionKind::Propagated {
                    let (source_width, _, _) = shape(&self.design.expression(*value).ty)?;
                    let raw = value_integer & ((1i128 << source_width) - 1);
                    if signed && raw & (1i128 << (source_width - 1)) != 0 {
                        raw - (1i128 << source_width)
                    } else {
                        raw
                    }
                } else {
                    value_integer
                }
            }
            ExprKind::Unary { op, operand } => {
                let a = i128::from(self.constant_integer(*operand)?);
                match op {
                    UnaryOp::Plus => a,
                    UnaryOp::Negate => -a,
                    UnaryOp::BitwiseNot => !a,
                    _ => return Err(unsupported("unsupported constant selection unary operator")),
                }
            }
            ExprKind::Binary { op, left, right } => {
                let a = i128::from(self.constant_integer(*left)?);
                let b = i128::from(self.constant_integer(*right)?);
                match op {
                    BinaryOp::Add => a + b,
                    BinaryOp::Subtract => a - b,
                    BinaryOp::Multiply => a * b,
                    BinaryOp::BitAnd => a & b,
                    BinaryOp::BitOr => a | b,
                    BinaryOp::BitXor => a ^ b,
                    BinaryOp::Divide if b != 0 => a / b,
                    BinaryOp::Modulo if b != 0 => a % b,
                    _ => {
                        return Err(unsupported(
                            "unsupported constant selection binary operator",
                        ));
                    }
                }
            }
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
            VirType::Integral { width, .. } | VirType::PackedStruct { width, .. } => Ok((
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

    fn offset(range: IndexRange, index: i64) -> Option<u32> {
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

    fn element(
        &mut self,
        value: ExprId,
        index: ExprId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        self.unordered_operands(&[value, index])?;
        let ty = &self.design.expression(value).ty;
        if let VirType::FixedArray { range, .. } = ty {
            let ExprKind::ArrayConstant(elements) = &self.design.expression(value).kind else {
                return Err(unsupported("symbolic unpacked arrays are not implemented"));
            };
            let index = self.constant_integer(index)?;
            if index < i64::from(range.left.min(range.right))
                || index > i64::from(range.left.max(range.right))
            {
                return Err(unsupported("constant array index out of bounds"));
            }
            let offset = (index - i64::from(range.left)).unsigned_abs() as usize;
            return self.eval_expr(elements[offset], state, context);
        }
        let a = self.eval_expr(value, state, context)?;
        let (range, element_width) = self.packed_dimension(ty)?;
        if let Ok(index) = self.constant_integer(index) {
            return Ok(match Self::offset(range, index) {
                Some(i) => {
                    self.formula
                        .logic_extract(a, (i + 1) * element_width - 1, i * element_width)
                }
                None => {
                    if shape(ty)?.2 {
                        self.formula.logic_x(element_width, false)
                    } else {
                        self.formula.logic_known(element_width, 0, false)
                    }
                }
            });
        }
        let i = self.eval_expr(index, state, context)?;
        if range.left.abs_diff(range.right) > 4095 {
            return Err(unsupported(
                "dynamic selection exceeds symbolic resource limit",
            ));
        }
        let mut result = if shape(ty)?.2 {
            self.formula.logic_x(element_width, false)
        } else {
            self.formula.logic_known(element_width, 0, false)
        };
        for index in range.left.min(range.right)..=range.left.max(range.right) {
            let index128 = i128::from(index);
            if i.width < 64 {
                let (min, max) = if i.signed {
                    (-(1i128 << (i.width - 1)), (1i128 << (i.width - 1)) - 1)
                } else {
                    (0, (1i128 << i.width) - 1)
                };
                if index128 < min || index128 > max {
                    continue;
                }
            }
            // Sign extension of negative literal indices above 64 bits is not implicit.
            if i.width > 64 && index < 0 {
                return Err(unsupported("wide negative dynamic selection index"));
            }
            let expected = self
                .formula
                .logic_known(i.width, index as i64 as u64, i.signed);
            let guard = self.formula.same_value(i.clone(), expected);
            let offset = Self::offset(range, i64::from(index)).unwrap();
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
