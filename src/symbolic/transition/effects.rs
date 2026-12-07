//! Storage effects used for ownership, pure observations, and evaluation-order checks.
use super::*;
use crate::symbolic::state::StorageId;

#[derive(Clone, Default)]
pub(super) struct Effects {
    pub rtl_call: bool,
    pub nondeterministic: bool,
    pub reads: BTreeSet<StorageId>,
    pub writes: BTreeSet<StorageId>,
    pub targets: Vec<LValue>,
}

impl Effects {
    fn extend(&mut self, other: Self) {
        self.rtl_call |= other.rtl_call;
        self.nondeterministic |= other.nondeterministic;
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
            LValue::Member { value, .. } => Self::lvalue_selectors(value, selectors),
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
            LValue::Member { value, .. }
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
        self.expr_effects_in(id, &mut BTreeSet::new())
    }

    fn expr_effects_in(&self, id: ExprId, calls: &mut BTreeSet<FunctionId>) -> Result<Effects> {
        let mut result = Effects::default();
        let mut children = Vec::new();
        match &self.design.expression(id).kind {
            ExprKind::DiagnosticCall { .. } | ExprKind::SampledValue(_) if !calls.is_empty() => {
                return Err(unsupported(
                    "RTL function requires explicit inputs and local computations",
                ));
            }
            ExprKind::Urandom if !calls.is_empty() => {
                return Err(unsupported("$urandom inside RTL function"));
            }
            ExprKind::Urandom => result.nondeterministic = true,
            ExprKind::Signal(id) => {
                result.reads.insert(StorageId::Signal(*id));
            }
            ExprKind::Variable(id) => {
                result.reads.insert(StorageId::Variable(*id));
            }
            ExprKind::Assignment(a) => {
                Self::target_roots(&a.target, &mut result.writes);
                if a.compound {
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
            | ExprKind::Member { value: operand, .. }
            | ExprKind::Cast { value: operand, .. }
            | ExprKind::IntegralCall {
                argument: operand, ..
            } => children.push(*operand),
            ExprKind::Binary { left, right, .. } => children.extend([*left, *right]),
            ExprKind::EnumStep {
                receiver, count, ..
            } => {
                children.push(*receiver);
                children.extend(count);
            }
            ExprKind::Inside { value, items } => {
                children.push(*value);
                children.extend(items.iter().flat_map(|item| item.operands()));
            }
            ExprKind::Ternary {
                condition,
                when_true,
                when_false,
            } => children.extend([*condition, *when_true, *when_false]),
            ExprKind::ElementSelect { value, index } => children.extend([*value, *index]),
            ExprKind::RangeSelect { value, selection } => {
                children.extend([*value, selection.left, selection.right])
            }
            ExprKind::StreamingConcat(stream) => {
                children.extend(expressions::stream_operands(stream)?)
            }
            ExprKind::Concat(parts)
            | ExprKind::AssignmentPattern(parts)
            | ExprKind::ArrayConstant(parts)
            | ExprKind::DiagnosticCall {
                arguments: parts, ..
            } => children.extend(parts),
            ExprKind::Replication { count, value } => children.extend([*count, *value]),
            ExprKind::Call {
                function,
                arguments,
            } => {
                result.extend(self.check_callee(*function, calls)?);
                result.rtl_call |= !self.design.is_model_function(*function);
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
            // The enclosing assignment accounts for the referenced storage read.
            ExprKind::LValueReference
            | ExprKind::Constant(_)
            | ExprKind::StringConstant(_)
            | ExprKind::Time { .. } => {}
        }
        for child in children {
            result.extend(self.expr_effects_in(child, calls)?);
        }
        Ok(result)
    }

    /// Only a call frame's private effects may disappear at the call site.
    pub(super) fn check_callee(
        &self,
        id: FunctionId,
        calls: &mut BTreeSet<FunctionId>,
    ) -> Result<Effects> {
        if self.design.is_model_function(id) {
            return Ok(Effects::default());
        }
        if let Some(summary) = self.checked_callees.borrow().get(&id) {
            return Ok(summary.clone());
        }
        let f = self.design.function(id);
        if calls.len() >= 32 {
            return Err(unsupported(format!(
                "RTL call depth exceeded at {}",
                f.name
            )));
        }
        if !calls.insert(id) {
            return Err(unsupported(format!("recursive RTL function {}", f.name)));
        }
        let body = self.stmt_effects_in(
            f.body.ok_or_else(|| unsupported("missing function body"))?,
            calls,
        )?;
        calls.remove(&id);
        for root in body.reads.union(&body.writes) {
            match *root {
                StorageId::Signal(s)
                    if self
                        .design
                        .enclosing_function(self.design.signal(s).scope)
                        .is_some() => {}
                StorageId::Variable(v)
                    if self
                        .design
                        .enclosing_function(self.design.variable(v).scope)
                        == Some(f.scope)
                        && (self.design.variable(v).lifetime == VariableLifetime::Automatic
                            || self.design.call_scratch.contains(&v)) => {}
                _ => {
                    return Err(unsupported(format!(
                        "RTL function captures nonlocal storage: {}",
                        f.name
                    )));
                }
            }
        }
        // Callers own the visible effects, including nested calls. Conservatively
        // claim the full word: a callee's local selectors are not caller expressions.
        let mut summary = Effects::default();
        summary.reads.extend(
            body.reads
                .into_iter()
                .filter(|r| matches!(r, StorageId::Signal(_))),
        );
        for root in body.writes {
            if let StorageId::Signal(s) = root {
                summary.writes.insert(root);
                summary.targets.push(LValue::Signal(s));
            }
        }
        self.checked_callees
            .borrow_mut()
            .insert(id, summary.clone());
        Ok(summary)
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
        self.stmt_effects_in(id, &mut BTreeSet::new())
    }

    pub(super) fn stmt_effects_in(
        &self,
        id: StatementId,
        calls: &mut BTreeSet<FunctionId>,
    ) -> Result<Effects> {
        let mut result = Effects::default();
        let mut expressions = Vec::new();
        let mut statements = Vec::new();
        match self.design.statement(id) {
            Statement::Empty | Statement::Break | Statement::Continue => {}
            Statement::ConcurrentAssertion(_) if calls.is_empty() => {}
            Statement::Expression(id) => expressions.push(*id),
            Statement::Return(value) if !calls.is_empty() => expressions.extend(value),
            Statement::For {
                initializers,
                condition,
                steps,
                body,
            } => {
                expressions.extend(initializers);
                expressions.extend(condition);
                expressions.extend(steps);
                statements.push(*body);
            }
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
                    expressions.extend(item.matches.iter().flat_map(|item| item.operands()));
                    statements.push(item.body);
                }
                statements.extend(default);
            }
            Statement::ImmediateAssertion { .. } if !calls.is_empty() => {
                return Err(unsupported("assertion inside an RTL function"));
            }
            Statement::ImmediateAssertion {
                kind:
                    ImmediateAssertionKind::Assert
                    | ImmediateAssertionKind::Assume
                    | ImmediateAssertionKind::Cover,
                timing: ImmediateAssertionTiming::Simple,
                condition,
                actions,
            } => {
                expressions.push(*condition);
                statements.extend(actions.pass);
                statements.extend(actions.fail);
            }
            Statement::ImmediateAssertion { .. } => {}
            other => {
                return Err(unsupported(format!(
                    "unsupported executable statement {other:?}"
                )));
            }
        }
        for expression in expressions {
            result.extend(self.expr_effects_in(expression, calls)?);
        }
        for statement in statements {
            result.extend(self.stmt_effects_in(statement, calls)?);
        }
        Ok(result)
    }
}
