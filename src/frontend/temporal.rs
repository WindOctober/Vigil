use super::*;

impl Lowerer {
    /// The supported single-clock assertion and its actions share one leading
    /// event. This context supplies omitted sampling clocks, not sampled reads.
    pub(super) fn clocked_assertion(
        &mut self,
        statement: &bridge::AstStatement,
        scope: ScopeId,
        category: TemporalCategory,
    ) -> Result<(TemporalId, AssertionActionBlock)> {
        let (root, timing) = self.clocked_temporal(
            statement.temporal,
            statement.leading_clock,
            statement.op == "Expect",
            &statement.source,
            scope,
            category,
        )?;
        let actions = self.actions(
            statement.body,
            statement.other,
            scope,
            ExprContext::Clocked(timing),
        )?;
        Ok((root, actions))
    }

    pub(super) fn clocked_temporal(
        &mut self,
        raw_temporal: u32,
        leading_clock: u32,
        is_expect: bool,
        raw_source: &bridge::AstSource,
        scope: ScopeId,
        category: TemporalCategory,
    ) -> Result<(TemporalId, TimingId)> {
        let defaults = self
            .assertion_defaults
            .get(&scope)
            .copied()
            .unwrap_or_default();
        let (raw, resolved_category) = self.temporal_node(raw_temporal, category)?;
        let (event, body, source, category) = if raw.kind == "Clocking" {
            (raw.timing, raw.a, &raw.source, resolved_category)
        } else {
            (
                // Static directives have no enclosing procedural event to infer.
                // For `expect`, only Slang can resolve that event's precedence.
                if leading_clock == 0 && !is_expect {
                    defaults.clock
                } else {
                    leading_clock
                },
                raw_temporal,
                raw_source,
                category,
            )
        };
        if event == 0 {
            return Err(self.unsupported("assertion clock", "unresolved", source));
        }
        let timing = self.timing(event, scope)?;
        let mut expression = self.temporal(body, scope, timing, category)?;
        if defaults.disable != 0
            && !matches!(
                self.design.temporal(expression).kind,
                TemporalExprKind::DisableIff { .. }
            )
        {
            let condition =
                self.expression(defaults.disable, scope, ExprContext::ExplicitClockOnly)?;
            let source = self.design.expression(condition).source;
            expression = self.design.add_temporal(TemporalExpr {
                kind: TemporalExprKind::DisableIff {
                    condition,
                    expression,
                },
                category,
                source,
            });
        }
        let source = self.source(source);
        let root = self.design.add_temporal(TemporalExpr {
            kind: TemporalExprKind::Clocking { timing, expression },
            category,
            source,
        });
        Ok((root, timing))
    }

    /// Inspect the instantiated body, not the assertion symbol. Repetition and
    /// local variable scopes belong to the use site and must not disappear.
    fn temporal_node(
        &mut self,
        raw: u32,
        mut category: TemporalCategory,
    ) -> Result<(bridge::AstTemporal, TemporalCategory)> {
        let mut node = self.session.pin_mut().temporal(raw)?;
        while node.repetition.is_empty() && node.local_vars.is_empty() {
            category = match node.kind.as_str() {
                "BoundSequence" => TemporalCategory::Sequence,
                "BoundProperty" => TemporalCategory::Property,
                _ => break,
            };
            node = self.session.pin_mut().temporal(node.a)?;
        }
        Ok((node, category))
    }

    fn temporal(
        &mut self,
        raw: u32,
        scope: ScopeId,
        clock: TimingId,
        category: TemporalCategory,
    ) -> Result<TemporalId> {
        use TemporalCategory::{Property, Sequence};
        let (n, category) = self.temporal_node(raw, category)?;
        let kind = match n.kind.as_str() {
            "BoundProperty" | "BoundSequence" if !n.local_vars.is_empty() => {
                if n.kind == "BoundSequence" || !n.repetition.is_empty() {
                    return Err(self.unsupported(
                        "assertion expression",
                        "assertion instance with local state",
                        &n.source,
                    ));
                }
                let mut locals = Vec::with_capacity(n.local_vars.len());
                for raw_local in n.local_vars {
                    let sym = self.session.pin_mut().symbol(raw_local)?;
                    let ty = self.ty(sym.ty)?;
                    let initializer = if sym.initializer != 0 {
                        Some(self.expression(
                            sym.initializer,
                            scope,
                            ExprContext::Clocked(clock),
                        )?)
                    } else {
                        None
                    };
                    let source = self.source(&sym.source);
                    let id = self.design.add_variable(Variable {
                        id: VariableId(0),
                        name: sym.name,
                        scope,
                        ty,
                        lifetime: VariableLifetime::Automatic,
                        is_const: sym.is_const,
                        initializer,
                        source,
                    });
                    self.bindings.insert(raw_local, Binding::Variable(id));
                    locals.push(id);
                }
                let body = self.temporal(n.a, scope, clock, Property)?;
                TemporalExprKind::LocalScope { locals, body }
            }
            "Simple" | "BoundSequence" | "SequenceWithMatch" => {
                let repetition = if n.repetition.is_empty() {
                    None
                } else {
                    Some(SequenceRepetition {
                        kind: match n.repetition.as_str() {
                            "Consecutive" => RepetitionKind::Consecutive,
                            "GoTo" => RepetitionKind::GoTo,
                            "NonConsecutive" => RepetitionKind::NonConsecutive,
                            other => return Err(self.unsupported("repetition", other, &n.source)),
                        },
                        range: range(&n.range)?,
                    })
                };
                if n.kind == "BoundSequence" || n.kind == "SequenceWithMatch" {
                    let mut match_items = Vec::with_capacity(n.match_items.len());
                    for item in n.match_items {
                        match_items.push(self.expression(
                            item,
                            scope,
                            ExprContext::Clocked(clock),
                        )?);
                    }
                    TemporalExprKind::SequenceWithMatch {
                        sequence: self.temporal(n.a, scope, clock, Sequence)?,
                        repetition,
                        match_items,
                    }
                } else {
                    TemporalExprKind::Simple {
                        expression: self.expression(n.expr, scope, ExprContext::Clocked(clock))?,
                        repetition,
                    }
                }
            }
            "Clocking" => {
                return Err(self.unsupported("clock flow", "nested/multiple clocks", &n.source));
            }
            "DisableIff" => TemporalExprKind::DisableIff {
                condition: self.expression(n.expr, scope, ExprContext::ExplicitClockOnly)?,
                expression: self.temporal(n.a, scope, clock, category)?,
            },
            "SequenceConcat" => {
                let mut elements = Vec::new();
                for e in n.elements {
                    elements.push(SequenceElement {
                        delay: range(&e.delay)?,
                        sequence: self.temporal(e.sequence, scope, clock, Sequence)?,
                        delay_source: None,
                    });
                }
                TemporalExprKind::SequenceConcat(elements)
            }
            "StrongWeak" => TemporalExprKind::StrongWeak {
                strength: if n.op == "Strong" {
                    Strength::Strong
                } else {
                    Strength::Weak
                },
                sequence: self.temporal(n.a, scope, clock, Sequence)?,
            },
            "Unary" => TemporalExprKind::Unary {
                op: match n.op.as_str() {
                    "Not" => UnaryTemporalOp::Not,
                    "NextTime" => UnaryTemporalOp::NextTime,
                    "SNextTime" => UnaryTemporalOp::SNextTime,
                    "Always" => UnaryTemporalOp::Always,
                    "SAlways" => UnaryTemporalOp::SAlways,
                    "Eventually" => UnaryTemporalOp::Eventually,
                    "SEventually" => UnaryTemporalOp::SEventually,
                    other => return Err(self.unsupported("temporal unary", other, &n.source)),
                },
                operand: self.temporal(n.a, scope, clock, Property)?,
                range: if n.range.present {
                    Some(range(&n.range)?)
                } else {
                    None
                },
            },
            "Binary" => {
                let (op, left_category, right_category) = match n.op.as_str() {
                    "OverlappedImplication" => {
                        (BinaryTemporalOp::OverlappedImplication, Sequence, Property)
                    }
                    "NonOverlappedImplication" => (
                        BinaryTemporalOp::NonOverlappedImplication,
                        Sequence,
                        Property,
                    ),
                    "And" => (BinaryTemporalOp::And, category, category),
                    "Or" => (BinaryTemporalOp::Or, category, category),
                    "Until" => (BinaryTemporalOp::Until, Property, Property),
                    "SUntil" => (BinaryTemporalOp::SUntil, Property, Property),
                    "UntilWith" => (BinaryTemporalOp::UntilWith, Property, Property),
                    "SUntilWith" => (BinaryTemporalOp::SUntilWith, Property, Property),
                    "Implies" => (BinaryTemporalOp::Implies, Property, Property),
                    "Iff" => (BinaryTemporalOp::Iff, Property, Property),
                    "Intersect" => (BinaryTemporalOp::Intersect, Sequence, Sequence),
                    "Throughout" => (BinaryTemporalOp::Throughout, Sequence, Sequence),
                    "Within" => (BinaryTemporalOp::Within, Sequence, Sequence),
                    other => return Err(self.unsupported("temporal binary", other, &n.source)),
                };
                let mut left = self.temporal(n.a, scope, clock, left_category)?;
                if matches!(
                    op,
                    BinaryTemporalOp::OverlappedImplication
                        | BinaryTemporalOp::NonOverlappedImplication
                ) && matches!(
                    self.design.temporal(left).kind,
                    TemporalExprKind::Binary {
                        op: BinaryTemporalOp::And,
                        ..
                    }
                ) && let Some(expression) = singleton_test(&mut self.design, left)
                {
                    left = self.design.add_temporal(TemporalExpr {
                        kind: TemporalExprKind::Simple {
                            expression,
                            repetition: None,
                        },
                        category: Sequence,
                        source: self.design.temporal(left).source,
                    });
                }
                TemporalExprKind::Binary {
                    op,
                    left,
                    right: self.temporal(n.b, scope, clock, right_category)?,
                }
            }
            kind => return Err(self.unsupported("assertion expression", kind, &n.source)),
        };
        let source = self.source(&n.source);
        Ok(self.design.add_temporal(TemporalExpr {
            kind,
            category,
            source,
        }))
    }
}
/// A repetition-free conjunction in an implication antecedent matches iff both
/// singleton sequences are definitely true on the same sample. No other SERE
/// is collapsed to a Boolean test.
fn singleton_test(design: &mut Design, id: TemporalId) -> Option<ExprId> {
    let node = design.temporal(id);
    let source = node.source;
    match node.kind {
        TemporalExprKind::Simple {
            expression,
            repetition: None,
        } => Some(expression),
        TemporalExprKind::Binary {
            op: BinaryTemporalOp::And,
            left,
            right,
        } if node.category == TemporalCategory::Sequence => {
            let left = singleton_test(design, left)?;
            let right = singleton_test(design, right)?;
            Some(design.add_expr(Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::LogicalAnd,
                    left,
                    right,
                },
                ty: VirType::Integral {
                    width: BitWidth(1),
                    signed: false,
                    four_state: true,
                },
                source,
            }))
        }
        _ => None,
    }
}

fn range(value: &bridge::AstRange) -> Result<CycleRange> {
    CycleRange::new(
        value.min,
        if value.unbounded {
            None
        } else {
            Some(value.max)
        },
    )
    .map_err(|e| FrontendError(e.to_string()))
}
