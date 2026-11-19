use super::*;

impl Lowerer {
    /// Resolve assertion defaults once, keeping an explicit clock/disable tree
    /// for downstream consumers. Explicit disable clauses override the default.
    pub(super) fn assertion_temporal(
        &mut self,
        statement: &bridge::AstStatement,
        scope: ScopeId,
        category: TemporalCategory,
    ) -> Result<TemporalId> {
        let (raw, _) = self.temporal_node(statement.temporal, category)?;
        let root = if raw.kind == "Clocking" {
            self.temporal(statement.temporal, scope, None, category)?
        } else {
            if statement.leading_clock == 0 {
                return Err(FrontendError("unresolved assertion clock".into()));
            }
            let timing = self.timing(statement.leading_clock, scope)?;
            let expression = self.temporal(statement.temporal, scope, Some(timing), category)?;
            let source = self.source(&statement.source);
            self.design.add_temporal(TemporalExpr {
                kind: TemporalExprKind::Clocking { timing, expression },
                category,
                source,
            })
        };
        let TemporalExprKind::Clocking { timing, expression } = self.design.temporal(root).kind
        else {
            unreachable!("assertion clock normalized above")
        };
        if statement.default_disable == 0
            || matches!(
                self.design.temporal(expression).kind,
                TemporalExprKind::DisableIff { .. }
            )
        {
            return Ok(root);
        }
        let condition = self.expression(
            statement.default_disable,
            scope,
            ExprContext::ExplicitClockOnly,
        )?;
        let source = self.design.expression(condition).source;
        let expression = self.design.add_temporal(TemporalExpr {
            kind: TemporalExprKind::DisableIff {
                condition,
                expression,
            },
            category,
            source,
        });
        let source = self.design.temporal(root).source;
        Ok(self.design.add_temporal(TemporalExpr {
            kind: TemporalExprKind::Clocking { timing, expression },
            category,
            source,
        }))
    }

    /// Inspect the instantiated body, not the assertion symbol. Repetition
    /// belongs to the use site and must not disappear while unwrapping it.
    fn temporal_node(
        &mut self,
        raw: u32,
        mut category: TemporalCategory,
    ) -> Result<(bridge::AstTemporal, TemporalCategory)> {
        let mut node = self.session.pin_mut().temporal(raw)?;
        while node.repetition.is_empty() {
            category = match node.kind.as_str() {
                "BoundSequence" => TemporalCategory::Sequence,
                "BoundProperty" => TemporalCategory::Property,
                _ => break,
            };
            node = self.session.pin_mut().temporal(node.a)?;
        }
        Ok((node, category))
    }

    pub(super) fn temporal(
        &mut self,
        raw: u32,
        scope: ScopeId,
        clock: Option<TimingId>,
        category: TemporalCategory,
    ) -> Result<TemporalId> {
        use TemporalCategory::{Property, Sequence};
        let (n, category) = self.temporal_node(raw, category)?;
        let kind = match n.kind.as_str() {
            "Simple" | "BoundSequence" => {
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
                if n.kind == "BoundSequence" {
                    TemporalExprKind::SequenceWithMatch {
                        sequence: self.temporal(n.a, scope, clock, Sequence)?,
                        repetition,
                        match_items: vec![],
                    }
                } else {
                    let clock = clock.ok_or_else(|| {
                        self.unsupported("assertion clock", "unresolved", &n.source)
                    })?;
                    TemporalExprKind::Simple {
                        expression: self.expression(n.expr, scope, ExprContext::Property(clock))?,
                        repetition,
                    }
                }
            }
            "Clocking" => {
                let timing = self.timing(n.timing, scope)?;
                if clock.is_some() {
                    return Err(self.unsupported(
                        "clock flow",
                        "nested/multiple clocks",
                        &n.source,
                    ));
                }
                TemporalExprKind::Clocking {
                    timing,
                    expression: self.temporal(n.a, scope, Some(timing), category)?,
                }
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
                TemporalExprKind::Binary {
                    op,
                    left: self.temporal(n.a, scope, clock, left_category)?,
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
