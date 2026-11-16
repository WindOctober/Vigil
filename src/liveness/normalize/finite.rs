use crate::vir::*;

/// A finite repetition count is not a finite horizon for goto/nonconsecutive
/// repetition: the gaps may be arbitrarily long.
fn bounded(repetition: Option<SequenceRepetition>) -> bool {
    repetition.is_none_or(|r| r.kind == RepetitionKind::Consecutive && r.range.max().is_some())
}

pub(super) fn is_finite(design: &Design, id: TemporalId) -> bool {
    use BinaryTemporalOp as B;
    use UnaryTemporalOp as U;
    let finite = |id| is_finite(design, id);
    match &design.temporal(id).kind {
        TemporalExprKind::Simple { repetition, .. } => bounded(*repetition),
        TemporalExprKind::SequenceConcat(elements) => elements
            .iter()
            .all(|e| e.delay.max().is_some() && finite(e.sequence)),
        TemporalExprKind::SequenceWithMatch {
            sequence,
            repetition,
            match_items,
        } => match_items.is_empty() && bounded(*repetition) && finite(*sequence),
        TemporalExprKind::FirstMatch {
            sequence,
            match_items,
        } => match_items.is_empty() && finite(*sequence),
        TemporalExprKind::StrongWeak { sequence, .. } => finite(*sequence),
        TemporalExprKind::Unary { op, operand, range } => {
            let bounded = match op {
                U::Not => range.is_none(),
                U::NextTime | U::SNextTime => range.is_none_or(|r| r.max() == Some(r.min())),
                U::Always | U::SAlways | U::Eventually | U::SEventually => {
                    range.is_some_and(|r| r.max().is_some())
                }
            };
            bounded && finite(*operand)
        }
        TemporalExprKind::Binary { op, left, right } => {
            matches!(
                op,
                B::And
                    | B::Or
                    | B::Intersect
                    | B::Throughout
                    | B::Within
                    | B::Implies
                    | B::Iff
                    | B::OverlappedImplication
                    | B::NonOverlappedImplication
                    | B::OverlappedFollowedBy
                    | B::NonOverlappedFollowedBy
            ) && finite(*left)
                && finite(*right)
        }
        TemporalExprKind::Conditional {
            then_expr,
            else_expr,
            ..
        } => finite(*then_expr) && else_expr.is_none_or(finite),
        TemporalExprKind::Case { items, default, .. } => {
            items.iter().all(|item| finite(item.body)) && default.is_none_or(finite)
        }
        _ => false,
    }
}
