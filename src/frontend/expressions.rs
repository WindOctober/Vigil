use super::*;

impl Lowerer {
    pub(super) fn optional_expr(
        &mut self,
        raw: u32,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<Option<ExprId>> {
        if raw == 0 {
            return Ok(None);
        }
        if self.session.pin_mut().expression(raw)?.kind == "EmptyArgument" {
            return Ok(None);
        }
        self.expression(raw, scope, context).map(Some)
    }

    pub(super) fn expression(
        &mut self,
        raw: u32,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<ExprId> {
        let n = self.session.pin_mut().expression(raw)?;
        let ty = self.ty(n.ty)?;
        let source = self.source(&n.source);
        if n.constant != 0 {
            return self.constant(n.constant, ty, source);
        }
        let kind = match n.kind.as_str() {
            "EmptyArgument" => {
                let ExprContext::PortOutput(signal) = context else {
                    return Err(self.unsupported("port value", "unbound placeholder", &n.source));
                };
                if self.design.signal(signal).ty != ty {
                    return Err(self.unsupported(
                        "port value",
                        "placeholder type mismatch",
                        &n.source,
                    ));
                }
                ExprKind::Signal(signal)
            }
            "NamedValue" => match self.binding(n.symbol)? {
                Binding::Signal(id) => ExprKind::Signal(id),
                Binding::Variable(id) => ExprKind::Variable(id),
                Binding::Constant(id) => self.design.expression(id).kind.clone(),
                _ => return Err(self.unsupported("value reference", &n.kind, &n.source)),
            },
            "UnaryOp"
                if matches!(
                    n.op.as_str(),
                    "Preincrement" | "Postincrement" | "Predecrement" | "Postdecrement"
                ) =>
            {
                ExprKind::Update {
                    target: self.lvalue(n.a, scope, context)?,
                    decrement: n.op.ends_with("decrement"),
                    postfix: n.op.starts_with("Post"),
                }
            }
            "UnaryOp" => ExprKind::Unary {
                op: unary(&n.op)?,
                operand: self.expression(n.a, scope, context)?,
            },
            "BinaryOp" => ExprKind::Binary {
                op: binary(&n.op)?,
                left: self.expression(n.a, scope, context)?,
                right: self.expression(n.b, scope, context)?,
            },
            "ConditionalOp" => ExprKind::Ternary {
                condition: self.expression(n.a, scope, context)?,
                when_true: self.expression(n.b, scope, context)?,
                when_false: self.expression(n.c, scope, context)?,
            },
            "MemberAccess" => ExprKind::PackedMember {
                value: self.expression(n.a, scope, context)?,
                field: n.field_index,
            },
            "ElementSelect" => ExprKind::ElementSelect {
                value: self.expression(n.a, scope, context)?,
                index: self.expression(n.b, scope, context)?,
            },
            "RangeSelect" => ExprKind::RangeSelect {
                value: self.expression(n.a, scope, context)?,
                selection: RangeSelection {
                    kind: selection(&n.op)?,
                    left: self.expression(n.b, scope, context)?,
                    right: self.expression(n.c, scope, context)?,
                },
            },
            "Concatenation" => ExprKind::Concat(
                n.args
                    .into_iter()
                    .map(|raw| self.expression(raw, scope, context))
                    .collect::<Result<_>>()?,
            ),
            "PackedPattern" => ExprKind::PackedPattern(
                n.args
                    .into_iter()
                    .map(|raw| self.expression(raw, scope, context))
                    .collect::<Result<_>>()?,
            ),
            "Replication" => ExprKind::Replication {
                count: self.expression(n.a, scope, context)?,
                value: self.expression(n.b, scope, context)?,
            },
            "Streaming" => {
                let mut streams = Vec::new();
                for part in n.streams {
                    streams.push(StreamElement {
                        operand: self.expression(part.operand, scope, context)?,
                        with: self.stream_selection(&part, scope, context)?,
                    });
                }
                ExprKind::StreamingConcat(StreamingConcat {
                    direction: stream_direction(n.slice_size),
                    slice_size: n.slice_size.max(1),
                    streams,
                })
            }
            "Conversion" => ExprKind::Cast {
                kind: conversion(&n.op)?,
                is_const_cast: n.flag,
                value: self.expression(n.a, scope, context)?,
            },
            "Assignment" => ExprKind::Assignment(AssignmentExpr {
                target: self.lvalue(n.a, scope, context)?,
                value: self.expression(n.b, scope, context)?,
                kind: if n.flag {
                    AssignmentKind::Nonblocking
                } else {
                    AssignmentKind::Blocking
                },
                op: if n.op.is_empty() {
                    None
                } else {
                    Some(compound(&n.op)?)
                },
                timing: if n.timing == 0 {
                    None
                } else {
                    Some(self.timing(n.timing, scope)?)
                },
            }),
            "Call" if !n.flag => {
                let Binding::Function(function) = self.binding(n.symbol)? else {
                    return Err(self.unsupported("call target", &n.op, &n.source));
                };
                let arguments = n
                    .args
                    .into_iter()
                    .map(|raw| {
                        self.expression(raw, scope, context)
                            .map(CallArgument::Input)
                    })
                    .collect::<Result<_>>()?;
                ExprKind::Call {
                    function,
                    arguments,
                }
            }
            "Call" => self.system_call(&n, scope, context)?,
            kind => return Err(self.unsupported("expression", kind, &n.source)),
        };
        Ok(self.design.add_expr(Expr { kind, ty, source }))
    }

    pub(super) fn lvalue(
        &mut self,
        raw: u32,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<LValue> {
        let n = self.session.pin_mut().expression(raw)?;
        Ok(match n.kind.as_str() {
            "NamedValue" => match self.binding(n.symbol)? {
                Binding::Signal(id) => LValue::Signal(id),
                Binding::Variable(id) => LValue::Variable(id),
                _ => return Err(self.unsupported("lvalue", "constant", &n.source)),
            },
            "MemberAccess" => LValue::PackedMember {
                value: Box::new(self.lvalue(n.a, scope, context)?),
                field: n.field_index,
            },
            "ElementSelect" => LValue::ElementSelect {
                value: Box::new(self.lvalue(n.a, scope, context)?),
                index: self.expression(n.b, scope, context)?,
            },
            "RangeSelect" => LValue::RangeSelect {
                value: Box::new(self.lvalue(n.a, scope, context)?),
                selection: RangeSelection {
                    kind: selection(&n.op)?,
                    left: self.expression(n.b, scope, context)?,
                    right: self.expression(n.c, scope, context)?,
                },
            },
            "Concatenation" => LValue::Concat(
                n.args
                    .into_iter()
                    .map(|raw| self.lvalue(raw, scope, context))
                    .collect::<Result<_>>()?,
            ),
            "Streaming" => {
                let mut streams = Vec::new();
                for part in n.streams {
                    streams.push(StreamElement {
                        operand: self.lvalue(part.operand, scope, context)?,
                        with: self.stream_selection(&part, scope, context)?,
                    });
                }
                LValue::StreamingConcat(StreamingConcat {
                    direction: stream_direction(n.slice_size),
                    slice_size: n.slice_size.max(1),
                    streams,
                })
            }
            kind => return Err(self.unsupported("lvalue", kind, &n.source)),
        })
    }

    fn stream_selection(
        &mut self,
        part: &bridge::AstStream,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<Option<StreamRange>> {
        Ok(match part.selection.as_str() {
            "" => None,
            "Index" => Some(StreamRange::Index(
                self.expression(part.left, scope, context)?,
            )),
            kind => Some(StreamRange::Range(RangeSelection {
                kind: selection(kind)?,
                left: self.expression(part.left, scope, context)?,
                right: self.expression(part.right, scope, context)?,
            })),
        })
    }

    fn system_call(
        &mut self,
        n: &bridge::AstExpr,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<ExprKind> {
        let args = &n.args;
        if n.op == "$time" && args.is_empty() {
            return Ok(ExprKind::Time {
                unit_exponent: n.time_unit,
            });
        }
        if matches!(n.op.as_str(), "$error" | "$warning" | "$info" | "$fatal") {
            let kind = match n.op.as_str() {
                "$error" => DiagnosticBuiltin::Error,
                "$warning" => DiagnosticBuiltin::Warning,
                "$info" => DiagnosticBuiltin::Info,
                _ => DiagnosticBuiltin::Fatal,
            };
            let arguments = args
                .iter()
                .map(|&raw| self.expression(raw, scope, context))
                .collect::<Result<_>>()?;
            return Ok(ExprKind::DiagnosticCall {
                kind,
                arguments,
                scope,
            });
        }
        if args.is_empty() {
            return Err(self.unsupported("system call", &n.op, &n.source));
        }
        let value = self.expression(args[0], scope, context)?;
        if matches!(n.op.as_str(), "$unsigned" | "$signed") && args.len() == 1 {
            return Ok(ExprKind::Cast {
                kind: ConversionKind::Signing,
                is_const_cast: false,
                value,
            });
        }
        let builtin = match n.op.as_str() {
            "$isunknown" => Some(IntegralBuiltin::IsUnknown),
            "$countones" => Some(IntegralBuiltin::CountOnes),
            "$onehot" => Some(IntegralBuiltin::OneHot),
            "$onehot0" => Some(IntegralBuiltin::OneHot0),
            "$clog2" => Some(IntegralBuiltin::Clog2),
            _ => None,
        };
        if let Some(function) = builtin {
            if args.len() != 1 {
                return Err(self.unsupported("system call arity", &n.op, &n.source));
            }
            return Ok(ExprKind::IntegralCall {
                function,
                argument: value,
            });
        }
        if n.op == "$sampled" && args.len() == 1 {
            return Ok(ExprKind::SampledValue(SampledValueExpr::Sampled { value }));
        }
        if !matches!(
            n.op.as_str(),
            "$past" | "$rose" | "$fell" | "$stable" | "$changed"
        ) {
            return Err(self.unsupported("system call", &n.op, &n.source));
        }
        let clock_arg = if n.op == "$past" { 3 } else { 1 };
        let resolved = if let Some(&raw) = args.get(clock_arg) {
            let info = self.session.pin_mut().expression(raw)?;
            if info.kind == "EmptyArgument" {
                context.inherited_clock()
            } else if info.kind == "ClockingEvent" {
                Some(self.timing(info.timing, scope)?)
            } else {
                return Err(self.unsupported("sampling clock", &info.kind, &info.source));
            }
        } else {
            context.inherited_clock()
        };
        let resolved =
            resolved.ok_or_else(|| self.unsupported("sampling clock", "unresolved", &n.source))?;
        let clock = SamplingClock::Resolved(resolved);
        let sampled = match n.op.as_str() {
            "$past" if args.len() <= 4 => SampledValueExpr::Past {
                value,
                ticks: self.optional_expr(args.get(1).copied().unwrap_or(0), scope, context)?,
                gate: self.optional_expr(args.get(2).copied().unwrap_or(0), scope, context)?,
                clock,
            },
            "$rose" | "$fell" | "$stable" | "$changed" if args.len() <= 2 => {
                let kind = match n.op.as_str() {
                    "$rose" => ValueChangeKind::Rose,
                    "$fell" => ValueChangeKind::Fell,
                    "$stable" => ValueChangeKind::Stable,
                    _ => ValueChangeKind::Changed,
                };
                SampledValueExpr::ValueChange { kind, value, clock }
            }
            _ => return Err(self.unsupported("system call", &n.op, &n.source)),
        };
        Ok(ExprKind::SampledValue(sampled))
    }
}

fn stream_direction(slice_size: u64) -> StreamingDirection {
    if slice_size == 0 {
        StreamingDirection::LeftToRight
    } else {
        StreamingDirection::RightToLeft
    }
}

macro_rules! mapped {
    ($name:ident, $ty:ident, $( $source:literal => $variant:ident ),+ $(,)?) => {
        fn $name(value: &str) -> Result<$ty> {
            Ok(match value { $( $source => $ty::$variant, )+
                _ => return Err(FrontendError(format!("unsupported {} {value}", stringify!($ty)))), })
        }
    };
}
mapped!(unary, UnaryOp, "Plus"=>Plus, "Minus"=>Negate, "LogicalNot"=>Not,
    "BitwiseNot"=>BitwiseNot, "BitwiseAnd"=>ReduceAnd, "BitwiseOr"=>ReduceOr,
    "BitwiseXor"=>ReduceXor, "BitwiseNand"=>ReduceNand, "BitwiseNor"=>ReduceNor, "BitwiseXnor"=>ReduceXnor);
mapped!(binary, BinaryOp, "Add"=>Add, "Subtract"=>Subtract, "Multiply"=>Multiply, "Divide"=>Divide,
    "Mod"=>Modulo, "Power"=>Power, "BinaryAnd"=>BitAnd, "BinaryOr"=>BitOr, "BinaryXor"=>BitXor,
    "BinaryXnor"=>BitXnor, "Equality"=>Equal, "Inequality"=>NotEqual, "CaseEquality"=>CaseEqual,
    "CaseInequality"=>CaseNotEqual, "WildcardEquality"=>WildcardEqual, "WildcardInequality"=>WildcardNotEqual,
    "GreaterThanEqual"=>GreaterEqual, "GreaterThan"=>Greater, "LessThanEqual"=>LessEqual, "LessThan"=>Less,
    "LogicalAnd"=>LogicalAnd, "LogicalOr"=>LogicalOr, "LogicalImplication"=>LogicalImplication,
    "LogicalEquivalence"=>LogicalEquivalence, "LogicalShiftLeft"=>LogicalShiftLeft,
    "LogicalShiftRight"=>LogicalShiftRight, "ArithmeticShiftLeft"=>ArithmeticShiftLeft, "ArithmeticShiftRight"=>ArithmeticShiftRight);
mapped!(compound, CompoundAssignmentOp, "Add"=>Add, "Subtract"=>Subtract, "Multiply"=>Multiply,
    "Divide"=>Divide, "Mod"=>Modulo, "BinaryAnd"=>BitAnd, "BinaryOr"=>BitOr, "BinaryXor"=>BitXor,
    "LogicalShiftLeft"=>LogicalShiftLeft, "LogicalShiftRight"=>LogicalShiftRight,
    "ArithmeticShiftLeft"=>ArithmeticShiftLeft, "ArithmeticShiftRight"=>ArithmeticShiftRight);
mapped!(selection, RangeSelectionKind, "Simple"=>Simple, "IndexedUp"=>IndexedUp, "IndexedDown"=>IndexedDown);
mapped!(conversion, ConversionKind, "Implicit"=>Implicit, "Explicit"=>Explicit, "Propagated"=>Propagated,
    "StreamingConcat"=>StreamingConcat, "BitstreamCast"=>BitstreamCast);
