//! Private call frames over the caller's shared RTL storage.

use super::*;

impl Builder<'_> {
    pub(super) fn function_call(
        &mut self,
        id: FunctionId,
        args: &[CallArgument],
        caller: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        let effects = self.check_callee(id, &mut BTreeSet::new())?;
        let function = self.design.function(id);
        if args.len() != function.arguments.len() {
            return Err(unsupported("function argument count mismatch"));
        }
        if !effects.writes.is_empty() && context == ExecutionContext::Combinational {
            return Err(unsupported(
                "stateful combinational function call requires event scheduling",
            ));
        }
        // Bind actuals before replacing the caller's private variables.
        let actuals = args
            .iter()
            .filter_map(|arg| match arg {
                CallArgument::Input(id) => Some(*id),
                _ => None,
            })
            .collect::<Vec<_>>();
        self.unordered_operands(&actuals)?;
        let mut locals = BTreeMap::new();
        for (formal, actual) in function.arguments.iter().zip(args) {
            let CallArgument::Input(expr) = actual else {
                return Err(unsupported("writable function argument"));
            };
            if formal.direction != ArgumentDirection::Input {
                return Err(unsupported("writable function formal"));
            }
            let ty = &self.design.variable(formal.variable).ty;
            self.check_storage_assignment(ty, *expr)?;
            let value = self.storage_expr(*expr, caller, context)?;
            let value = arrays::cast_storage(&mut self.formula, value, ty)?;
            locals.insert(formal.variable, value);
        }
        if !self.function_stack.insert(id) || self.function_stack.len() > 32 {
            return Err(unsupported(
                "recursive or excessively nested symbolic function call",
            ));
        }
        let body = function
            .body
            .ok_or_else(|| unsupported("function body is unavailable"))?;
        let shared = !effects.writes.is_empty();
        let mut private = SymState::default();
        let frame = if !shared && effects.reads.is_empty() {
            &mut private
        } else {
            caller
        };
        let previous = std::mem::replace(&mut frame.locals, locals);
        let value = self.function_return(body, frame, context, shared, function.return_variable);
        frame.locals = previous;
        self.function_stack.remove(&id);
        arrays::cast_storage(&mut self.formula, value?, &function.return_type)
    }

    /// Execute on the caller's current store: the next ordered call sees
    /// blocking writes immediately. Branches merge stores as well as results.
    pub(super) fn function_return(
        &mut self,
        id: StatementId,
        state: &mut SymState,
        context: ExecutionContext,
        shared: bool,
        return_var: Option<VariableId>,
    ) -> Result<Logic> {
        match self.design.statement(id) {
            Statement::Return(Some(expr)) => self.storage_expr(*expr, state, context),
            Statement::Expression(expr)
                if return_var.is_some()
                    && matches!(
                        &self.design.expression(*expr).kind,
                        ExprKind::Assignment(a)
                            if a.kind == AssignmentKind::Blocking
                                && !a.compound
                                && a.timing.is_none()
                                && a.target == LValue::Variable(return_var.unwrap())
                    ) =>
            {
                let ExprKind::Assignment(a) = &self.design.expression(*expr).kind else {
                    unreachable!()
                };
                self.storage_expr(a.value, state, context)
            }
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                let mut live = statements
                    .iter()
                    .copied()
                    .filter(|s| !matches!(self.design.statement(*s), Statement::Empty))
                    .collect::<Vec<_>>();
                let last = live
                    .pop()
                    .ok_or_else(|| unsupported("function has no return"))?;
                for s in live {
                    self.execute(s, state, context)?;
                }
                self.function_return(last, state, context, shared, return_var)
            }
            Statement::If {
                check: UniquePriorityCheck::None,
                condition,
                then_branch,
                else_branch: Some(other),
            } => {
                let condition = self.eval_expr(*condition, state, context)?;
                let guard = self.formula.is_true(condition);
                let mut yes = state.clone();
                let mut no = state.clone();
                let a =
                    self.function_return(*then_branch, &mut yes, context, shared, return_var)?;
                let b = self.function_return(*other, &mut no, context, shared, return_var)?;
                if shared {
                    yes.locals.clear();
                    no.locals.clear();
                    *state = self.merge(guard.clone(), yes, no)?;
                }
                Ok(self.formula.logic_ite(guard, a, b))
            }
            Statement::Case {
                condition:
                    condition @ (CaseCondition::Normal
                    | CaseCondition::WildcardJustZ
                    | CaseCondition::Inside),
                check,
                subject,
                items,
                default,
            } if (*condition == CaseCondition::Inside
                || matches!(
                    check,
                    UniquePriorityCheck::None | UniquePriorityCheck::Unique
                ))
                && (default.is_some() || *condition == CaseCondition::Normal) =>
            {
                let value = self.eval_expr(*subject, state, context)?;
                let Some(default) = default else {
                    // Without a default, accept only when the subject is provably
                    // known and its entire unsigned domain is covered by constants.
                    let domain_width = self.unsigned_case_width(*subject)?;
                    let known = self.formula.is_known(value.clone());
                    if domain_width > 12
                        || !matches!(*known.node(), crate::symbolic::formula::Node::Bool(true))
                    {
                        return Err(unsupported(
                            "pure helper requires total return / if-else / supported case with default",
                        ));
                    }
                    let count = 1usize << domain_width;
                    let mut entries: Vec<Option<StatementId>> = vec![None; count];
                    let mut covered = 0usize;
                    for item in items {
                        for label in &item.matches {
                            let InsideItem::Value(pattern) = label else {
                                return Err(unsupported("range label outside case inside"));
                            };
                            let Ok(index) = self.constant_integer(*pattern) else {
                                return Err(unsupported(
                                    "pure helper requires total return / if-else / supported case with default",
                                ));
                            };
                            if index >= 0 && (index as usize) < count {
                                let slot = &mut entries[index as usize];
                                if slot.is_none() {
                                    *slot = Some(item.body);
                                    covered += 1;
                                }
                            }
                        }
                    }
                    if covered != count {
                        return Err(unsupported(
                            "pure helper requires total return / if-else / supported case with default",
                        ));
                    }
                    if !shared {
                        let mut table = Vec::with_capacity(count);
                        for body in entries {
                            table.push(self.function_return(
                                body.unwrap(),
                                &mut state.clone(),
                                context,
                                false,
                                return_var,
                            )?);
                        }
                        let selector = if value.width() == domain_width {
                            value.payload()
                        } else {
                            self.formula.extract(value.payload(), domain_width - 1, 0)
                        };
                        return Ok(self.case_tree(selector, &table));
                    }
                    let mut remaining = state.clone();
                    let last = entries.pop().unwrap().unwrap();
                    let mut result =
                        self.function_return(last, &mut remaining, context, true, return_var)?;
                    remaining.locals.clear();
                    for (index, body) in entries.into_iter().enumerate().rev() {
                        let pat =
                            self.formula
                                .logic_known(value.width(), index as u64, value.signed());
                        let guard = self.formula.same_value(value.clone(), pat);
                        let mut arm = state.clone();
                        let branch = self.function_return(
                            body.unwrap(),
                            &mut arm,
                            context,
                            true,
                            return_var,
                        )?;
                        arm.locals.clear();
                        remaining = self.merge(guard.clone(), arm, remaining)?;
                        result = self.formula.logic_ite(guard, branch, result);
                    }
                    *state = remaining;
                    return Ok(result);
                };
                let mut remaining = state.clone();
                let mut result =
                    self.function_return(*default, &mut remaining, context, shared, return_var)?;
                remaining.locals.clear();
                // Compile small constant cases to a balanced decision DAG rather
                // than a long equality chain. This is an encoding optimization,
                // not enumeration of executions or a restriction on rank types.
                if !shared
                    && *condition == CaseCondition::Normal
                    && value.width() <= 12
                    && items.len() >= 8
                {
                    let mut entries = Vec::new();
                    let mut eligible = true;
                    for item in items {
                        for label in &item.matches {
                            let InsideItem::Value(pattern) = label else {
                                return Err(unsupported("range label outside case inside"));
                            };
                            if shape(&self.design.expression(*pattern).ty)?.0 != value.width() {
                                eligible = false;
                                continue;
                            }
                            if let Ok(index) = self.constant_integer(*pattern) {
                                let index = (index as u64 & ((1u64 << value.width()) - 1)) as usize;
                                entries.push((index, item.body));
                            } else {
                                eligible = false;
                            }
                        }
                    }
                    if eligible {
                        let mut table = vec![result.clone(); 1usize << value.width()];
                        let mut seen = BTreeSet::new();
                        for (index, body) in entries {
                            if seen.insert(index) {
                                table[index] = self.function_return(
                                    body,
                                    &mut state.clone(),
                                    context,
                                    false,
                                    return_var,
                                )?;
                            }
                        }
                        let selected = self.case_tree(value.payload(), &table);
                        let known = self.formula.is_known(value);
                        return Ok(self.formula.logic_ite(known, selected, result));
                    }
                }
                for item in items.iter().rev() {
                    let guard = if *condition == CaseCondition::Inside {
                        let hit = self.matches_any(value.clone(), &item.matches, state, context)?;
                        self.formula.is_true(hit)
                    } else {
                        let mut guard = self.formula.boolean(false);
                        for item in &item.matches {
                            let InsideItem::Value(pattern) = item else {
                                return Err(unsupported("range label outside case inside"));
                            };
                            let pattern = self.pure_expr(*pattern, state, context)?;
                            let equal = self.formula.case_label_matches(
                                *condition,
                                value.clone(),
                                pattern,
                            )?;
                            guard = self.formula.or(guard, equal);
                        }
                        guard
                    };
                    let mut arm = state.clone();
                    let branch =
                        self.function_return(item.body, &mut arm, context, shared, return_var)?;
                    if shared {
                        arm.locals.clear();
                        remaining = self.merge(guard.clone(), arm, remaining)?;
                    }
                    result = self.formula.logic_ite(guard, branch, result);
                }
                if shared {
                    *state = remaining;
                }
                Ok(result)
            }
            _ => Err(unsupported(
                "pure helper requires total return / if-else / supported case with default",
            )),
        }
    }

    /// Return the tightest unsigned width guaranteed to cover all values of `expr`
    /// after peeling zero-extending unsigned casts.
    fn unsigned_case_width(&self, mut expr: ExprId) -> Result<u32> {
        loop {
            let (outer_w, outer_s, _) = shape(&self.design.expression(expr).ty)?;
            if let ExprKind::Cast { value: inner, .. } = self.design.expression(expr).kind {
                let (inner_w, inner_s, _) = shape(&self.design.expression(inner).ty)?;
                if !inner_s && inner_w <= outer_w {
                    expr = inner;
                    continue;
                }
            }
            if outer_s {
                return Err(unsupported(
                    "pure helper requires total return / if-else / supported case with default",
                ));
            }
            return Ok(outer_w);
        }
    }

    fn case_tree(&mut self, index: Term, values: &[Logic]) -> Logic {
        if values.iter().all(|v| *v == values[0]) {
            return values[0].clone();
        }
        let bit = values.len().ilog2() - 1;
        let selected = self.formula.extract(index.clone(), bit, bit);
        let one = self.formula.bits(1, 1);
        let high = self.formula.eq(selected, one);
        let (low_values, high_values) = values.split_at(values.len() / 2);
        let low = self.case_tree(index.clone(), low_values);
        let high_value = self.case_tree(index, high_values);
        self.formula.logic_ite(high, high_value, low)
    }
}
