//! Side-effect-free automatic functions evaluated as shared symbolic expressions.
//! The admitted statement subset is a total tree of return / if / ordinary case.

use super::*;

impl Builder<'_> {
    pub(super) fn function_call(
        &mut self,
        id: FunctionId,
        args: &[CallArgument],
        caller: &mut SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        if !self.design.is_model_function(id) {
            return Err(unsupported(
                "only validated model helpers support symbolic function calls",
            ));
        }
        let function = self.design.function(id);
        if function.default_lifetime != VariableLifetime::Automatic
            || args.len() != function.arguments.len()
        {
            return Err(unsupported(
                "symbolic calls require automatic input-only functions",
            ));
        }
        // Evaluate actuals in the caller before entering the callee. Each invocation
        // owns a fresh symbolic state; caller values are available only through explicit inputs.
        let actuals = args
            .iter()
            .filter_map(|arg| match arg {
                CallArgument::Input(id) => Some(*id),
                _ => None,
            })
            .collect::<Vec<_>>();
        self.unordered_operands(&actuals)?;
        let mut state = SymState::default();
        for (formal, actual) in function.arguments.iter().zip(args) {
            let CallArgument::Input(expr) = actual else {
                return Err(unsupported("writable function argument"));
            };
            if formal.direction != ArgumentDirection::Input {
                return Err(unsupported("writable function formal"));
            }
            let value = self.eval_expr(*expr, caller, context)?;
            let value = self
                .formula
                .cast_logic(value, &self.design.variable(formal.variable).ty)?;
            state.locals.insert(formal.variable, value);
        }
        if !self.function_stack.insert(id) || self.function_stack.len() > 32 {
            return Err(unsupported(
                "recursive or excessively nested symbolic function call",
            ));
        }
        let body = function
            .body
            .ok_or_else(|| unsupported("function body is unavailable"))?;
        let value = self.function_return(body, &state, context);
        self.function_stack.remove(&id);
        self.formula.cast_logic(value?, &function.return_type)
    }

    fn function_return(
        &mut self,
        id: StatementId,
        state: &SymState,
        context: ExecutionContext,
    ) -> Result<Logic> {
        match self.design.statement(id) {
            Statement::Return(Some(expression)) => self.pure_expr(*expression, state, context),
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                let bodies: Vec<_> = statements
                    .iter()
                    .copied()
                    .filter(|id| !matches!(self.design.statement(*id), Statement::Empty))
                    .collect();
                if bodies.len() != 1 {
                    return Err(unsupported(
                        "pure helper blocks require one complete return tree",
                    ));
                }
                self.function_return(bodies[0], state, context)
            }
            Statement::If {
                check: UniquePriorityCheck::None,
                condition,
                then_branch,
                else_branch: Some(other),
            } => {
                let condition = self.pure_expr(*condition, state, context)?;
                let guard = self.formula.is_true(condition);
                let yes = self.function_return(*then_branch, state, context)?;
                let no = self.function_return(*other, state, context)?;
                // Procedural if takes the else branch on X/Z, unlike ?: merging.
                Ok(self.formula.logic_ite(guard, yes, no))
            }
            Statement::Case {
                condition: CaseCondition::Normal,
                check: UniquePriorityCheck::None,
                subject,
                items,
                default: Some(default),
            } => {
                let value = self.pure_expr(*subject, state, context)?;
                let mut result = self.function_return(*default, state, context)?;
                // Compile small constant cases to a balanced decision DAG rather
                // than a long equality chain. This is an encoding optimization,
                // not enumeration of executions or a restriction on rank types.
                if value.width() <= 12 && items.len() >= 8 {
                    let mut entries = Vec::new();
                    let mut eligible = true;
                    for item in items {
                        for pattern in &item.matches {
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
                                table[index] = self.function_return(body, state, context)?;
                            }
                        }
                        let selected = self.case_tree(value.payload(), &table);
                        let known = self.formula.is_known(value);
                        return Ok(self.formula.logic_ite(known, selected, result));
                    }
                }
                for item in items.iter().rev() {
                    let mut guard = self.formula.boolean(false);
                    for pattern in &item.matches {
                        let pattern = self.pure_expr(*pattern, state, context)?;
                        let equal = self.formula.same_value(value.clone(), pattern);
                        guard = self.formula.or(guard, equal);
                    }
                    let branch = self.function_return(item.body, state, context)?;
                    result = self.formula.logic_ite(guard, branch, result);
                }
                Ok(result)
            }
            _ => Err(unsupported(
                "pure helper requires total return / if-else / ordinary case with default",
            )),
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
