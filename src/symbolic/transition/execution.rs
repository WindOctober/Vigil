use super::*;

impl Builder<'_> {
    pub(super) fn collect_writes(
        &self,
        id: StatementId,
        writes: &mut BTreeSet<SignalId>,
    ) -> Result<()> {
        for root in self.statement_effects(id)?.writes {
            if let crate::symbolic::state::StorageId::Signal(id) = root {
                writes.insert(id);
            }
        }
        Ok(())
    }

    pub(super) fn check_observer(&self, id: StatementId) -> Result<()> {
        match self.design.statement(id) {
            Statement::Empty => Ok(()),
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                for &id in statements {
                    self.check_observer(id)?;
                }
                Ok(())
            }
            Statement::Expression(id) => match &self.design.expression(*id).kind {
                ExprKind::DiagnosticCall { arguments, .. } => {
                    for &id in arguments {
                        self.observer_expression(id)?;
                    }
                    Ok(())
                }
                _ => Err(unsupported("assertion action may affect design state")),
            },
            _ => Err(unsupported(
                "non-diagnostic assertion action requires scheduling semantics",
            )),
        }
    }

    fn observer_expression(&self, id: ExprId) -> Result<()> {
        match &self.design.expression(id).kind {
            ExprKind::Constant(_)
            | ExprKind::StringConstant(_)
            | ExprKind::Signal(_)
            | ExprKind::Variable(_)
            | ExprKind::Time { .. } => Ok(()),
            ExprKind::Unary { operand, .. } | ExprKind::Cast { value: operand, .. } => {
                self.observer_expression(*operand)
            }
            ExprKind::Binary { left, right, .. } => {
                self.observer_expression(*left)?;
                self.observer_expression(*right)
            }
            _ => Err(unsupported(
                "unsupported observer argument; cannot establish absence of side effects",
            )),
        }
    }

    pub(super) fn execute(
        &mut self,
        id: StatementId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<()> {
        match self.design.statement(id) {
            Statement::Empty => {}
            Statement::ImmediateAssertion {
                kind,
                timing: ImmediateAssertionTiming::Simple,
                condition,
                actions,
            } if context == ExecutionContext::Initial => match kind {
                ImmediateAssertionKind::Assume
                    if actions
                        .pass
                        .iter()
                        .chain(&actions.fail)
                        .all(|id| matches!(self.design.statement(*id), Statement::Empty)) =>
                {
                    let value = self.pure_expr(*condition, state, context)?;
                    state.constraints.push(self.formula.is_true(value));
                }
                ImmediateAssertionKind::Assert => {
                    self.observer_expression(*condition)?;
                    for action in actions.pass.iter().chain(&actions.fail) {
                        self.check_observer(*action)?;
                    }
                }
                _ => return Err(unsupported("unsupported initial assertion actions or kind")),
            },
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                for &id in statements {
                    self.execute(id, state, context)?;
                }
            }
            Statement::VariableDecl(id) => {
                let variable = self.design.variable(*id);
                if variable.lifetime != VariableLifetime::Automatic {
                    return Err(unsupported(
                        "static procedural local requires persistent storage",
                    ));
                }
                let value = if let Some(expr) = variable.initializer {
                    self.eval_expr(expr, state, context)?
                } else {
                    let (w, s, f) = shape(&variable.ty)?;
                    if f {
                        self.formula.logic_x(w, s)
                    } else {
                        self.formula.logic_known(w, 0, s)
                    }
                };
                state.locals.insert(*id, value);
            }
            Statement::Expression(id) => {
                if let ExprKind::Assignment(a) = &self.design.expression(*id).kind {
                    self.assignment(a, state, context, true)?;
                } else {
                    self.eval_expr(*id, state, context)?;
                }
            }
            Statement::If {
                check: UniquePriorityCheck::None,
                condition,
                then_branch,
                else_branch,
            } => {
                let condition = self.eval_expr(*condition, state, context)?;
                let guard = self.formula.is_true(condition);
                let mut yes = state.clone();
                let mut no = state.clone();
                self.execute(*then_branch, &mut yes, context)?;
                if let Some(id) = else_branch {
                    self.execute(*id, &mut no, context)?;
                }
                *state = self.merge(guard, yes, no)?;
            }
            Statement::Case {
                condition: CaseCondition::Normal,
                check: UniquePriorityCheck::None,
                subject,
                items,
                default,
            } => {
                let value = self.eval_expr(*subject, state, context)?;
                let mut remaining = state.clone();
                let mut arms = Vec::new();
                for item in items {
                    let mut matched = self.formula.boolean(false);
                    for &pattern in &item.matches {
                        let mut evaluated = remaining.clone();
                        let pattern = self.eval_expr(pattern, &mut evaluated, context)?;
                        let eq = self.formula.same_value(value.clone(), pattern);
                        // Once this item matched, later labels in the item are skipped.
                        remaining = self.merge(matched.clone(), remaining, evaluated)?;
                        matched = self.formula.or(matched, eq);
                    }
                    let mut arm = remaining.clone();
                    self.execute(item.body, &mut arm, context)?;
                    arms.push((matched, arm));
                }
                if let Some(id) = default {
                    self.execute(*id, &mut remaining, context)?;
                }
                // Tests run forward; selection is assembled backward for first-match priority.
                for (guard, arm) in arms.into_iter().rev() {
                    remaining = self.merge(guard, arm, remaining)?;
                }
                *state = remaining;
            }
            other => return Err(unsupported(format!("unsupported step statement {other:?}"))),
        }
        Ok(())
    }

    pub(super) fn merge(
        &mut self,
        guard: BoolTerm,
        yes: SymState,
        no: SymState,
    ) -> Result<SymState> {
        let mut out = SymState::default();
        let not_guard = self.formula.not(guard.clone());
        for condition in &yes.constraints {
            out.constraints
                .push(self.formula.or(not_guard.clone(), condition.clone()));
        }
        for condition in &no.constraints {
            out.constraints
                .push(self.formula.or(guard.clone(), condition.clone()));
        }
        for id in yes
            .signals
            .keys()
            .chain(no.signals.keys())
            .copied()
            .collect::<BTreeSet<_>>()
        {
            let (width, signed, _) = shape(&self.design.signal(id).ty)?;
            let missing = self.formula.logic_x(width, signed);
            let a = yes.signals.get(&id).unwrap_or(&missing);
            let b = no.signals.get(&id).unwrap_or(&missing);
            out.signals.insert(
                id,
                self.formula.logic_ite(guard.clone(), a.clone(), b.clone()),
            );
            let missing = self.formula.bits(width, 0);
            let a = yes.assigned.get(&id).unwrap_or(&missing);
            let b = no.assigned.get(&id).unwrap_or(&missing);
            out.assigned
                .insert(id, self.formula.ite(guard.clone(), a.clone(), b.clone()));
        }
        for id in yes
            .locals
            .keys()
            .chain(no.locals.keys())
            .copied()
            .collect::<BTreeSet<_>>()
        {
            let a = yes
                .locals
                .get(&id)
                .ok_or_else(|| unsupported("branch-local lifetime cannot be merged"))?;
            let b = no
                .locals
                .get(&id)
                .ok_or_else(|| unsupported("branch-local lifetime cannot be merged"))?;
            out.locals.insert(
                id,
                self.formula.logic_ite(guard.clone(), a.clone(), b.clone()),
            );
        }
        for id in yes
            .pending
            .keys()
            .chain(no.pending.keys())
            .copied()
            .collect::<BTreeSet<_>>()
        {
            // Preserve a common scheduled prefix once; only branch-specific
            // writes gain a guard. Absence never writes the old value back.
            let a = yes.pending.get(&id).map(Vec::as_slice).unwrap_or(&[]);
            let b = no.pending.get(&id).map(Vec::as_slice).unwrap_or(&[]);
            let shared = a.iter().zip(b).take_while(|(a, b)| a == b).count();
            let mut writes = a[..shared].to_vec();
            for (branch, condition) in [
                (&a[shared..], guard.clone()),
                (&b[shared..], not_guard.clone()),
            ] {
                for write in branch {
                    let mut write = write.clone();
                    write.guard = self.formula.and(condition.clone(), write.guard);
                    writes.push(write);
                }
            }
            out.pending.insert(id, writes);
        }
        Ok(out)
    }
}
