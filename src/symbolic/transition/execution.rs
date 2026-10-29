use super::*;

impl Builder<'_> {
    pub(super) fn collect_writes(
        &self,
        id: StatementId,
        writes: &mut BTreeSet<SignalId>,
    ) -> Result<()> {
        match self.design.statement(id) {
            Statement::Empty | Statement::VariableDecl(_) => {}
            Statement::ImmediateAssertion { .. } => {}
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                for id in statements {
                    self.collect_writes(*id, writes)?;
                }
            }
            Statement::Timed { statement, .. } => self.collect_writes(*statement, writes)?,
            Statement::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.collect_writes(*then_branch, writes)?;
                if let Some(id) = else_branch {
                    self.collect_writes(*id, writes)?;
                }
            }
            Statement::Case { items, default, .. } => {
                for item in items {
                    self.collect_writes(item.body, writes)?;
                }
                if let Some(id) = default {
                    self.collect_writes(*id, writes)?;
                }
            }
            Statement::Expression(id) => {
                let ExprKind::Assignment(a) = &self.design.expression(*id).kind else {
                    return Err(unsupported(
                        "only assignments are executable expression statements",
                    ));
                };
                match a.target {
                    LValue::Signal(id) => {
                        writes.insert(id);
                    }
                    LValue::Variable(_) => {}
                    _ => {
                        return Err(unsupported(
                            "procedural writes require whole packed storage",
                        ));
                    }
                }
            }
            other => {
                return Err(unsupported(format!(
                    "unsupported executable statement {other:?}"
                )));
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
        env: &mut Environment,
        clocked: bool,
    ) -> Result<()> {
        match self.design.statement(id) {
            Statement::Empty => {}
            Statement::ImmediateAssertion {
                kind,
                timing: ImmediateAssertionTiming::Simple,
                condition,
                actions,
            } if env.initializing => match kind {
                ImmediateAssertionKind::Assume
                    if actions
                        .pass
                        .iter()
                        .chain(&actions.fail)
                        .all(|id| matches!(self.design.statement(*id), Statement::Empty)) =>
                {
                    let value = self.expression(*condition, env)?;
                    env.constraints.push(self.formula.is_true(value));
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
                    self.execute(id, env, clocked)?;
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
                    self.expression(expr, env)?
                } else {
                    let (w, s, f) = shape(&variable.ty)?;
                    if f {
                        self.formula.logic_x(w, s)
                    } else {
                        self.formula.logic_known(w, 0, s)
                    }
                };
                env.locals.insert(*id, value);
            }
            Statement::Expression(id) => {
                let ExprKind::Assignment(a) = &self.design.expression(*id).kind else {
                    return Err(unsupported("non-assignment execution"));
                };
                if a.timing.is_some() {
                    return Err(unsupported("intra-assignment timing"));
                }
                if env.initializing && a.kind != AssignmentKind::Blocking {
                    return Err(unsupported(
                        "initial process nonblocking assignment requires time-zero scheduling",
                    ));
                }
                let mut value = self.expression(a.value, env)?;
                if let Some(op) = a.op {
                    let previous = match a.target {
                        LValue::Signal(id) => self.signal(id, env)?,
                        LValue::Variable(id) => env
                            .locals
                            .get(&id)
                            .ok_or_else(|| unsupported("compound assignment to unbound local"))?
                            .clone(),
                        _ => return Err(unsupported("compound selected assignment")),
                    };
                    let op = match op {
                        CompoundAssignmentOp::Add => BinaryOp::Add,
                        CompoundAssignmentOp::Subtract => BinaryOp::Subtract,
                        CompoundAssignmentOp::Multiply => BinaryOp::Multiply,
                        CompoundAssignmentOp::Divide => BinaryOp::Divide,
                        CompoundAssignmentOp::Modulo => BinaryOp::Modulo,
                        CompoundAssignmentOp::BitAnd => BinaryOp::BitAnd,
                        CompoundAssignmentOp::BitOr => BinaryOp::BitOr,
                        CompoundAssignmentOp::BitXor => BinaryOp::BitXor,
                        CompoundAssignmentOp::LogicalShiftLeft => BinaryOp::LogicalShiftLeft,
                        CompoundAssignmentOp::LogicalShiftRight => BinaryOp::LogicalShiftRight,
                        CompoundAssignmentOp::ArithmeticShiftLeft => BinaryOp::ArithmeticShiftLeft,
                        CompoundAssignmentOp::ArithmeticShiftRight => {
                            BinaryOp::ArithmeticShiftRight
                        }
                    };
                    value = self.formula.binary_logic(op, previous, value)?;
                }
                match a.target {
                    LValue::Signal(id) => {
                        let signal = self.design.signal(id);
                        if !matches!(
                            signal.storage,
                            SignalStorage::Variable {
                                is_const: false,
                                ..
                            }
                        ) {
                            return Err(unsupported("procedural write to a net or const variable"));
                        }
                        let value = self.formula.cast_logic(value, &signal.ty)?;
                        match (clocked, a.kind) {
                            (true, AssignmentKind::Nonblocking) => {
                                env.pending.insert(id, value);
                            }
                            (false, AssignmentKind::Blocking) => {
                                env.signals.insert(id, value);
                            }
                            _ => {
                                return Err(unsupported(
                                    "clocked signal writes must be NBA; combinational writes must be blocking",
                                ));
                            }
                        }
                    }
                    LValue::Variable(id) => {
                        let variable = self.design.variable(id);
                        if a.kind != AssignmentKind::Blocking
                            || variable.lifetime != VariableLifetime::Automatic
                            || variable.is_const
                        {
                            return Err(unsupported(
                                "only blocking automatic-local writes are supported",
                            ));
                        }
                        let value = self.formula.cast_logic(value, &variable.ty)?;
                        env.locals.insert(id, value);
                    }
                    _ => return Err(unsupported("selected procedural target")),
                }
            }
            Statement::If {
                check: UniquePriorityCheck::None,
                condition,
                then_branch,
                else_branch,
            } => {
                let condition = self.expression(*condition, env)?;
                let guard = self.formula.is_true(condition);
                let mut yes = env.clone();
                let mut no = env.clone();
                self.execute(*then_branch, &mut yes, clocked)?;
                if let Some(id) = else_branch {
                    self.execute(*id, &mut no, clocked)?;
                }
                *env = self.merge(guard, yes, no)?;
            }
            Statement::Case {
                condition: CaseCondition::Normal,
                check: UniquePriorityCheck::None,
                subject,
                items,
                default,
            } => {
                let value = self.expression(*subject, env)?;
                let mut result = env.clone();
                if let Some(id) = default {
                    self.execute(*id, &mut result, clocked)?;
                }
                // Reverse assembly retains first-match priority without path enumeration.
                for item in items.iter().rev() {
                    let mut guard = self.formula.boolean(false);
                    for id in &item.matches {
                        let pattern = self.expression(*id, env)?;
                        let eq = self.formula.same_value(value.clone(), pattern);
                        guard = self.formula.or(guard, eq);
                    }
                    let mut arm = env.clone();
                    self.execute(item.body, &mut arm, clocked)?;
                    result = self.merge(guard, arm, result)?;
                }
                *env = result;
            }
            other => return Err(unsupported(format!("unsupported step statement {other:?}"))),
        }
        Ok(())
    }

    fn merge(&mut self, guard: Term, yes: Environment, no: Environment) -> Result<Environment> {
        let mut out = Environment {
            initializing: yes.initializing,
            ..Environment::default()
        };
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
            let a = yes
                .signals
                .get(&id)
                .ok_or_else(|| unsupported("incomplete combinational assignment (latch)"))?;
            let b = no
                .signals
                .get(&id)
                .ok_or_else(|| unsupported("incomplete combinational assignment (latch)"))?;
            out.signals.insert(
                id,
                self.formula.logic_ite(guard.clone(), a.clone(), b.clone()),
            );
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
            let a = yes
                .pending
                .get(&id)
                .cloned()
                .unwrap_or(self.before[&id].clone());
            let b = no
                .pending
                .get(&id)
                .cloned()
                .unwrap_or(self.before[&id].clone());
            out.pending
                .insert(id, self.formula.logic_ite(guard.clone(), a, b));
        }
        Ok(out)
    }
}
