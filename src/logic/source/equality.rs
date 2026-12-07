//! Source spans identify occurrences, not sampled values. Resolved types, storage
//! identities, argument modes, selectors and sampling clocks are semantic.
use crate::vir::*;
use std::collections::HashSet;

fn pairs<T>(a: &[T], b: &[T], mut eq: impl FnMut(&T, &T) -> bool) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| eq(a, b))
}

fn optional<T>(a: &Option<T>, b: &Option<T>, eq: impl FnOnce(&T, &T) -> bool) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => eq(a, b),
        (None, None) => true,
        _ => false,
    }
}

pub(super) fn same_expr(design: &Design, a: ExprId, b: ExprId) -> bool {
    Comparison {
        design,
        equal: HashSet::new(),
    }
    .expr(&a, &b)
}
struct Comparison<'a> {
    design: &'a Design,
    equal: HashSet<(ExprId, ExprId)>,
}
impl Comparison<'_> {
    fn expr(&mut self, a: &ExprId, b: &ExprId) -> bool {
        if a == b {
            return true;
        }
        let (ea, eb) = (self.design.expression(*a), self.design.expression(*b));
        if ea.ty != eb.ty {
            return false;
        }
        use ExprKind as E;
        let equal = match (&ea.kind, &eb.kind) {
            (
                E::Assignment(_)
                | E::Update { .. }
                | E::Urandom
                | E::LValueReference
                | E::DiagnosticCall { .. },
                _,
            ) => false,
            (E::Signal(a), E::Signal(b)) => return a == b,
            (E::Variable(a), E::Variable(b)) => return a == b,
            (E::Constant(a), E::Constant(b)) => return a == b,
            (E::StringConstant(a), E::StringConstant(b)) => return a == b,
            (E::Time { unit_exponent: a }, E::Time { unit_exponent: b }) => return a == b,
            _ if self.equal.contains(&(*a, *b)) => return true,
            (E::Concat(a), E::Concat(b))
            | (E::ArrayConstant(a), E::ArrayConstant(b))
            | (E::AssignmentPattern(a), E::AssignmentPattern(b)) => {
                pairs(a, b, |a, b| self.expr(a, b))
            }
            (E::StreamingConcat(a), E::StreamingConcat(b)) => self.stream(a, b, Self::expr),
            (E::SampledValue(a), E::SampledValue(b)) => self.sampled(a, b),
            (
                E::Member { field, value },
                E::Member {
                    field: field2,
                    value: value2,
                },
            ) => field == field2 && self.expr(value, value2),
            (
                E::Call {
                    function,
                    arguments,
                },
                E::Call {
                    function: function2,
                    arguments: arguments2,
                },
            ) => function == function2 && pairs(arguments, arguments2, |a, b| self.argument(a, b)),
            (
                E::Unary { op, operand },
                E::Unary {
                    op: op2,
                    operand: operand2,
                },
            ) => op == op2 && self.expr(operand, operand2),
            (
                E::Binary { op, left, right },
                E::Binary {
                    op: op2,
                    left: left2,
                    right: right2,
                },
            ) => op == op2 && self.expr(left, left2) && self.expr(right, right2),
            (
                E::Ternary {
                    condition,
                    when_true,
                    when_false,
                },
                E::Ternary {
                    condition: condition2,
                    when_true: when_true2,
                    when_false: when_false2,
                },
            ) => {
                self.expr(condition, condition2)
                    && self.expr(when_true, when_true2)
                    && self.expr(when_false, when_false2)
            }
            (
                E::ElementSelect { value, index },
                E::ElementSelect {
                    value: value2,
                    index: index2,
                },
            ) => self.expr(value, value2) && self.expr(index, index2),
            (
                E::RangeSelect { value, selection },
                E::RangeSelect {
                    value: value2,
                    selection: selection2,
                },
            ) => self.expr(value, value2) && self.range(selection, selection2),
            (
                E::Replication { count, value },
                E::Replication {
                    count: count2,
                    value: value2,
                },
            ) => self.expr(count, count2) && self.expr(value, value2),
            (
                E::Inside { value, items },
                E::Inside {
                    value: value2,
                    items: items2,
                },
            ) => self.expr(value, value2) && pairs(items, items2, |a, b| self.item(a, b)),
            (
                E::Cast {
                    kind,
                    is_const_cast,
                    value,
                },
                E::Cast {
                    kind: kind2,
                    is_const_cast: is_const_cast2,
                    value: value2,
                },
            ) => kind == kind2 && is_const_cast == is_const_cast2 && self.expr(value, value2),
            (
                E::IntegralCall { function, argument },
                E::IntegralCall {
                    function: function2,
                    argument: argument2,
                },
            ) => function == function2 && self.expr(argument, argument2),
            (
                E::EnumStep {
                    backwards,
                    receiver,
                    count,
                    members,
                    default,
                },
                E::EnumStep {
                    backwards: backwards2,
                    receiver: receiver2,
                    count: count2,
                    members: members2,
                    default: default2,
                },
            ) => {
                backwards == backwards2
                    && self.expr(receiver, receiver2)
                    && optional(count, count2, |a, b| self.expr(a, b))
                    && pairs(members, members2, |a, b| self.expr(a, b))
                    && self.expr(default, default2)
            }
            _ => false,
        };
        if equal {
            self.equal.insert((*a, *b));
        }
        equal
    }
    fn sampled(&mut self, a: &SampledValueExpr, b: &SampledValueExpr) -> bool {
        use SampledValueExpr as S;
        match (a, b) {
            (S::Sampled { value }, S::Sampled { value: value2 }) => self.expr(value, value2),
            (
                S::ValueChange { kind, clock, value },
                S::ValueChange {
                    kind: kind2,
                    clock: clock2,
                    value: value2,
                },
            ) => kind == kind2 && self.clock(*clock, *clock2) && self.expr(value, value2),
            (
                S::Past {
                    clock,
                    value,
                    ticks,
                    gate,
                },
                S::Past {
                    clock: clock2,
                    value: value2,
                    ticks: ticks2,
                    gate: gate2,
                },
            ) => {
                self.clock(*clock, *clock2)
                    && self.expr(value, value2)
                    && optional(ticks, ticks2, |a, b| self.expr(a, b))
                    && optional(gate, gate2, |a, b| self.expr(a, b))
            }
            _ => false,
        }
    }
    fn clock(
        &mut self,
        SamplingClock::Resolved(a): SamplingClock,
        SamplingClock::Resolved(b): SamplingClock,
    ) -> bool {
        if a == b {
            return true;
        }
        // Separately elaborated signal events may denote the same sample trace.
        // Do not equate unrecognized controls merely because neither resolved.
        match (&self.design.timing(a).kind, &self.design.timing(b).kind) {
            (
                TimingControlKind::SignalEvent {
                    edge,
                    expression,
                    iff,
                },
                TimingControlKind::SignalEvent {
                    edge: e,
                    expression: x,
                    iff: g,
                },
            ) => edge == e && self.expr(expression, x) && optional(iff, g, |a, b| self.expr(a, b)),
            _ => false,
        }
    }
    fn range(&mut self, a: &RangeSelection, b: &RangeSelection) -> bool {
        a.kind == b.kind && self.expr(&a.left, &b.left) && self.expr(&a.right, &b.right)
    }
    fn stream<T>(
        &mut self,
        a: &StreamingConcat<T>,
        b: &StreamingConcat<T>,
        operand: fn(&mut Self, &T, &T) -> bool,
    ) -> bool {
        a.direction == b.direction
            && a.slice_size == b.slice_size
            && pairs(&a.streams, &b.streams, |a, b| {
                operand(self, &a.operand, &b.operand)
                    && optional(&a.with, &b.with, |a, b| match (a, b) {
                        (StreamRange::Index(a), StreamRange::Index(b)) => self.expr(a, b),
                        (StreamRange::Range(a), StreamRange::Range(b)) => self.range(a, b),
                        _ => false,
                    })
            })
    }
    fn item(&mut self, a: &InsideItem, b: &InsideItem) -> bool {
        match (a, b) {
            (InsideItem::Value(a), InsideItem::Value(b)) => self.expr(a, b),
            (
                InsideItem::Range { lower, upper },
                InsideItem::Range {
                    lower: lower2,
                    upper: upper2,
                },
            ) => {
                optional(lower, lower2, |a, b| self.expr(a, b))
                    && optional(upper, upper2, |a, b| self.expr(a, b))
            }
            _ => false,
        }
    }
    fn argument(&mut self, a: &CallArgument, b: &CallArgument) -> bool {
        use CallArgument as A;
        match (a, b) {
            (A::Input(a), A::Input(b)) => self.expr(a, b),
            (A::Output(a), A::Output(b)) => optional(a, b, |a, b| self.place(a, b)),
            (A::Ref(a), A::Ref(b))
            | (A::ConstRef(a), A::ConstRef(b))
            | (A::InOut(a), A::InOut(b)) => self.place(a, b),
            _ => false,
        }
    }
    fn place(&mut self, a: &LValue, b: &LValue) -> bool {
        use LValue as V;
        match (a, b) {
            (V::Signal(a), V::Signal(b)) => a == b,
            (V::Variable(a), V::Variable(b)) => a == b,
            (V::Concat(a), V::Concat(b)) => pairs(a, b, |a, b| self.place(a, b)),
            (V::StreamingConcat(a), V::StreamingConcat(b)) => self.stream(a, b, Self::place),
            (
                V::Member { field, value },
                V::Member {
                    field: field2,
                    value: value2,
                },
            ) => field == field2 && self.place(value, value2),
            (
                V::ElementSelect { index, value },
                V::ElementSelect {
                    index: index2,
                    value: value2,
                },
            ) => self.expr(index, index2) && self.place(value, value2),
            (
                V::RangeSelect { selection, value },
                V::RangeSelect {
                    selection: selection2,
                    value: value2,
                },
            ) => self.range(selection, selection2) && self.place(value, value2),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn types_clocks_and_impure_occurrences_are_not_interchangeable() {
        let mut d = Design::new("test");
        let ty = |width| VirType::Integral {
            width: BitWidth(width),
            signed: false,
            four_state: true,
        };
        let add = |d: &mut Design, kind, width| d.add_expr(Expr::new(kind, ty(width)));
        let signal = ExprKind::Signal(SignalId(0));
        let a = add(&mut d, signal.clone(), 1);
        let b = add(&mut d, signal.clone(), 1);
        let wide = add(&mut d, signal, 2);
        let other = add(&mut d, ExprKind::Signal(SignalId(1)), 1);
        assert!(same_expr(&d, a, b));
        assert!(!same_expr(&d, a, wide));
        assert!(!same_expr(&d, a, other));
        let mut past = |edge, expression| {
            let timing = d.add_timing(TimingControl {
                source: None,
                kind: TimingControlKind::SignalEvent {
                    edge,
                    expression,
                    iff: None,
                },
            });
            add(
                &mut d,
                ExprKind::SampledValue(SampledValueExpr::Past {
                    value: a,
                    gate: None,
                    ticks: None,
                    clock: SamplingClock::Resolved(timing),
                }),
                1,
            )
        };
        let p = past(EdgeKind::PosEdge, a);
        let q = past(EdgeKind::PosEdge, b);
        let n = past(EdgeKind::NegEdge, b);
        let o = past(EdgeKind::PosEdge, other);
        assert!(same_expr(&d, p, q));
        assert!(!same_expr(&d, p, n));
        assert!(!same_expr(&d, p, o));
        let mut random = || {
            let r = add(&mut d, ExprKind::Urandom, 32);
            add(
                &mut d,
                ExprKind::Unary {
                    op: UnaryOp::Not,
                    operand: r,
                },
                1,
            )
        };
        let r = random();
        let s = random();
        assert!(!same_expr(&d, r, s));
    }
}
