use super::{PropertyId, ScopeId, SourceSpan, StatementId, TemporalId};

/// Concurrent assertion directives; blocking `expect` belongs to the statement tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PropertyKind {
    Assert,
    Assume,
    CoverProperty,
    CoverSequence,
    Restrict,
}

/// Optional assertion action statements, not part of the temporal expression.
/// Legality of actions for each assertion kind is established by the frontend.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct AssertionActionBlock {
    pub pass: Option<StatementId>,
    pub fail: Option<StatementId>,
}

impl AssertionActionBlock {
    /// Reports must have read-only operands. Only a failure may report fatal
    /// severity when projecting an assertion onto hardware traces.
    pub(crate) fn is_diagnostic_only(&self, design: &super::Design) -> bool {
        use super::{DiagnosticBuiltin, ExprId, ExprKind, Statement, StatementBlockKind};

        fn read_only(d: &super::Design, id: ExprId) -> bool {
            match &d.expression(id).kind {
                ExprKind::Constant(_)
                | ExprKind::StringConstant(_)
                | ExprKind::Time { .. }
                | ExprKind::Signal(_)
                | ExprKind::Variable(_) => true,
                ExprKind::Unary { operand, .. }
                | ExprKind::Cast { value: operand, .. }
                | ExprKind::Member { value: operand, .. }
                | ExprKind::IntegralCall {
                    argument: operand, ..
                } => read_only(d, *operand),
                ExprKind::ElementSelect { value, index } => {
                    read_only(d, *value) && read_only(d, *index)
                }
                ExprKind::RangeSelect { value, selection } => {
                    read_only(d, *value)
                        && read_only(d, selection.left)
                        && read_only(d, selection.right)
                }
                ExprKind::Concat(parts)
                | ExprKind::ArrayConstant(parts)
                | ExprKind::AssignmentPattern(parts) => parts.iter().all(|&id| read_only(d, id)),
                ExprKind::Replication { count, value } => {
                    read_only(d, *count) && read_only(d, *value)
                }
                ExprKind::Ternary {
                    condition,
                    when_true,
                    when_false,
                } => {
                    read_only(d, *condition)
                        && read_only(d, *when_true)
                        && read_only(d, *when_false)
                }
                ExprKind::Binary { left, right, .. } => read_only(d, *left) && read_only(d, *right),
                ExprKind::EnumStep {
                    receiver, count, ..
                } => read_only(d, *receiver) && count.is_none_or(|id| read_only(d, id)),
                ExprKind::Inside { value, items } => {
                    read_only(d, *value)
                        && items
                            .iter()
                            .flat_map(|item| item.operands())
                            .all(|id| read_only(d, id))
                }
                _ => false,
            }
        }
        fn report(d: &super::Design, id: StatementId, on_failure: bool) -> bool {
            match d.statement(id) {
                Statement::Empty => true,
                Statement::Block {
                    kind: StatementBlockKind::Sequential,
                    statements,
                    ..
                } => statements.iter().all(|&id| report(d, id, on_failure)),
                Statement::Expression(id) => {
                    let ExprKind::DiagnosticCall {
                        kind, arguments, ..
                    } = &d.expression(*id).kind
                    else {
                        return false;
                    };
                    let allowed = match kind {
                        DiagnosticBuiltin::Error
                        | DiagnosticBuiltin::Warning
                        | DiagnosticBuiltin::Info
                        | DiagnosticBuiltin::Display
                        | DiagnosticBuiltin::Strobe => true,
                        DiagnosticBuiltin::Fatal => on_failure,
                    };
                    allowed && arguments.iter().all(|&arg| read_only(d, arg))
                }
                _ => false,
            }
        }
        self.pass.is_none_or(|id| report(design, id, false))
            && self.fail.is_none_or(|id| report(design, id, true))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImmediateAssertionKind {
    Assert,
    Assume,
    Cover,
}

/// Preserves simple, `#0`, and `final` immediate assertion forms.
/// Scheduling their evaluation and actions is an execution-layer responsibility.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImmediateAssertionTiming {
    Simple,
    Deferred,
    Final,
}

/// A clocked directive; procedural attempts are started by a statement, not
/// unconditionally by the property's clock.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Property {
    pub id: PropertyId,
    pub name: String,
    pub scope: ScopeId,
    pub kind: PropertyKind,
    pub procedural: bool,
    /// True for properties loaded from an external `--lemmas` file rather than RTL.
    pub auxiliary: bool,
    /// Includes clocking and disable wrappers in their original nesting order.
    pub expression: TemporalId,
    pub actions: AssertionActionBlock,
    pub source: Option<SourceSpan>,
}

impl Property {
    pub(crate) fn display_label(&self, design: &super::Design) -> String {
        if !self.name.is_empty() {
            return self.name.clone();
        }
        if let Some(span) = self.source
            && let Some(path) = design.source_files.get(span.file as usize)
        {
            return format!("{path}:{}", span.start);
        }
        format!("unnamed property#{}", self.id.0)
    }
}
