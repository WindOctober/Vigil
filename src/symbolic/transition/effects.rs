//! Storage effects used for ownership, pure observations, and evaluation-order checks.
use super::*;
use crate::symbolic::state::StorageId;

#[derive(Default)]
pub(super) struct Effects {
    pub reads: BTreeSet<StorageId>,
    pub writes: BTreeSet<StorageId>,
    pub targets: Vec<LValue>,
}

impl Effects {
    fn extend(&mut self, other: Self) {
        self.reads.extend(other.reads);
        self.writes.extend(other.writes);
        self.targets.extend(other.targets);
    }

    pub fn independent(&self, other: &Self) -> bool {
        self.writes.is_disjoint(&other.reads)
            && self.writes.is_disjoint(&other.writes)
            && other.writes.is_disjoint(&self.reads)
    }
}

impl Builder<'_> {
    pub(super) fn lvalue_selectors(target: &LValue, selectors: &mut Vec<ExprId>) {
        match target {
            LValue::Signal(_) | LValue::Variable(_) => {}
            LValue::PackedMember { value, .. } => Self::lvalue_selectors(value, selectors),
            LValue::ElementSelect { value, index } => {
                Self::lvalue_selectors(value, selectors);
                selectors.push(*index);
            }
            LValue::RangeSelect { value, selection } => {
                Self::lvalue_selectors(value, selectors);
                selectors.extend([selection.left, selection.right]);
            }
            LValue::Concat(parts) => {
                for part in parts {
                    Self::lvalue_selectors(part, selectors);
                }
            }
            LValue::StreamingConcat(_) => {}
        }
    }

    pub(super) fn target_roots(target: &LValue, roots: &mut BTreeSet<StorageId>) {
        match target {
            LValue::Signal(id) => {
                roots.insert(StorageId::Signal(*id));
            }
            LValue::Variable(id) => {
                roots.insert(StorageId::Variable(*id));
            }
            LValue::PackedMember { value, .. }
            | LValue::ElementSelect { value, .. }
            | LValue::RangeSelect { value, .. } => Self::target_roots(value, roots),
            LValue::Concat(parts) => {
                for part in parts {
                    Self::target_roots(part, roots);
                }
            }
            LValue::StreamingConcat(_) => {}
        }
    }

    pub(super) fn expression_effects(&self, id: ExprId) -> Result<Effects> {
        let mut result = Effects::default();
        let mut children = Vec::new();
        match &self.design.expression(id).kind {
            ExprKind::Signal(id) => {
                result.reads.insert(StorageId::Signal(*id));
            }
            ExprKind::Variable(id) => {
                result.reads.insert(StorageId::Variable(*id));
            }
            ExprKind::Assignment(a) => {
                Self::target_roots(&a.target, &mut result.writes);
                if a.op.is_some() {
                    result.reads.extend(result.writes.iter().copied());
                }
                Self::lvalue_selectors(&a.target, &mut children);
                result.targets.push(a.target.clone());
                children.push(a.value);
            }
            ExprKind::Update { target, .. } => {
                Self::target_roots(target, &mut result.writes);
                result.reads.extend(result.writes.iter().copied());
                Self::lvalue_selectors(target, &mut children);
                result.targets.push(target.clone());
            }
            ExprKind::Unary { operand, .. }
            | ExprKind::PackedMember { value: operand, .. }
            | ExprKind::Cast { value: operand, .. }
            | ExprKind::IntegralCall {
                argument: operand, ..
            } => children.push(*operand),
            ExprKind::Binary { left, right, .. } => children.extend([*left, *right]),
            ExprKind::Ternary {
                condition,
                when_true,
                when_false,
            } => children.extend([*condition, *when_true, *when_false]),
            ExprKind::ElementSelect { value, index } => children.extend([*value, *index]),
            ExprKind::RangeSelect { value, selection } => {
                children.extend([*value, selection.left, selection.right])
            }
            ExprKind::Concat(parts)
            | ExprKind::PackedPattern(parts)
            | ExprKind::ArrayConstant(parts) => children.extend(parts),
            ExprKind::Replication { count, value } => children.extend([*count, *value]),
            ExprKind::Call {
                function,
                arguments,
            } => {
                if !self.design.is_model_function(*function) {
                    return Err(unsupported(
                        "RTL function effects require a call-frame execution model",
                    ));
                }
                for arg in arguments {
                    let CallArgument::Input(id) = arg else {
                        return Err(unsupported("writable function argument"));
                    };
                    children.push(*id);
                }
            }
            ExprKind::SampledValue(sampled) => match sampled {
                SampledValueExpr::Sampled { value }
                | SampledValueExpr::ValueChange { value, .. } => children.push(*value),
                SampledValueExpr::Past {
                    value, ticks, gate, ..
                } => {
                    children.push(*value);
                    children.extend(ticks.iter().chain(gate).copied());
                }
            },
            ExprKind::Constant(_) | ExprKind::StringConstant(_) | ExprKind::Time { .. } => {}
            _ => return Err(unsupported("unsupported expression effects")),
        }
        for child in children {
            result.extend(self.expression_effects(child)?);
        }
        Ok(result)
    }

    /// Do not select one arbitrary result for order-sensitive operand evaluation.
    /// This conservative check uses whole storage roots, including packed slices.
    pub(super) fn unordered_operands(&self, operands: &[ExprId]) -> Result<()> {
        let mut previous = Effects::default();
        for &id in operands {
            let next = self.expression_effects(id)?;
            if !previous.independent(&next) {
                return Err(unsupported("order-dependent expression side effects"));
            }
            previous.extend(next);
        }
        Ok(())
    }

    pub(super) fn statement_effects(&self, id: StatementId) -> Result<Effects> {
        let mut result = Effects::default();
        let mut expressions = Vec::new();
        let mut statements = Vec::new();
        match self.design.statement(id) {
            Statement::Empty => {}
            Statement::Expression(id) => expressions.push(*id),
            Statement::VariableDecl(id) => {
                expressions.extend(self.design.variable(*id).initializer)
            }
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements: body,
                ..
            } => statements.extend(body),
            Statement::Timed { statement, .. } => statements.push(*statement),
            Statement::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                expressions.push(*condition);
                statements.push(*then_branch);
                statements.extend(else_branch);
            }
            Statement::Case {
                subject,
                items,
                default,
                ..
            } => {
                expressions.push(*subject);
                for item in items {
                    expressions.extend(&item.matches);
                    statements.push(item.body);
                }
                statements.extend(default);
            }
            // Observers are validated separately; never import their actions as RTL.
            Statement::ImmediateAssertion { .. } => {}
            other => {
                return Err(unsupported(format!(
                    "unsupported executable statement {other:?}"
                )));
            }
        }
        for expression in expressions {
            result.extend(self.expression_effects(expression)?);
        }
        for statement in statements {
            result.extend(self.statement_effects(statement)?);
        }
        Ok(result)
    }
}
