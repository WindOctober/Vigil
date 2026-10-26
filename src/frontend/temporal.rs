use super::*;

impl Lowerer {
    pub(super) fn temporal(
        &mut self,
        raw: u32,
        scope: ScopeId,
        clock: Option<TimingId>,
        category: TemporalCategory,
    ) -> Result<TemporalId> {
        use TemporalCategory::{Property, Sequence};
        let n = self.session.pin_mut().temporal(raw)?;
        let kind = match n.kind.as_str() {
            "Simple" => {
                let clock = clock
                    .ok_or_else(|| self.unsupported("assertion clock", "unresolved", &n.source))?;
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
                TemporalExprKind::Simple {
                    expression: self.expression(n.expr, scope, ExprContext::Property(clock))?,
                    repetition,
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
