use super::*;
use crate::symbolic::formula::Node;
use packed_writes::PackedWrite;

#[derive(Clone)]
struct Path {
    guard: BoolTerm,
    state: Box<SymState>,
}

#[derive(Default)]
struct Flow {
    running: Option<Path>,
    broken: Option<Path>,
    continued: Option<Path>,
}

impl Flow {
    fn running(path: Path) -> Self {
        Self {
            running: Some(path),
            ..Self::default()
        }
    }
}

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

    pub(super) fn execute(
        &mut self,
        id: StatementId,
        state: &mut SymState,
        context: ExecutionContext,
    ) -> Result<()> {
        let path = Path {
            guard: self.formula.boolean(true),
            state: Box::new(std::mem::take(state)),
        };
        let flow = self.execute_path(id, path, context, false)?;
        *state = *flow.running.expect("no loop exits at top level").state;
        Ok(())
    }

    fn execute_path(
        &mut self,
        id: StatementId,
        mut path: Path,
        context: ExecutionContext,
        in_loop: bool,
    ) -> Result<Flow> {
        if self.skip_comb_statement(id) {
            return Ok(Flow::running(path));
        }
        let state = &mut *path.state;
        match self.design.statement(id) {
            Statement::Empty => {}
            Statement::ConcurrentAssertion(id) if context == ExecutionContext::Clocked => {
                state.starts.insert(*id, self.formula.boolean(true));
            }
            Statement::ImmediateAssertion {
                kind: kind @ (ImmediateAssertionKind::Assert | ImmediateAssertionKind::Cover),
                timing: ImmediateAssertionTiming::Simple,
                condition,
                actions,
            } => {
                if context == ExecutionContext::Initial && *kind == ImmediateAssertionKind::Assert {
                    if actions.is_diagnostic_only(self.design) {
                        let value = self.pure_expr(*condition, state, context)?;
                        if matches!(self.formula.is_true(value).node(), Node::Bool(true)) {
                            return Ok(Flow::running(path));
                        }
                    }
                    return Err(unsupported("unsupported initial assertion actions or kind"));
                }
                return self.execute_branches(
                    *condition,
                    actions.pass,
                    actions.fail,
                    path,
                    context,
                    in_loop,
                );
            }
            Statement::ImmediateAssertion {
                kind,
                timing: ImmediateAssertionTiming::Simple,
                condition,
                actions,
            } if matches!(
                context,
                ExecutionContext::Initial | ExecutionContext::Clocked
            ) =>
            {
                match kind {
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
                    _ => return Err(unsupported("unsupported initial assertion actions or kind")),
                }
            }
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                scope,
            } => {
                let mut flow = Flow::running(path);
                for &id in statements {
                    let Some(active) = flow.running.take() else {
                        break;
                    };
                    let next = self.execute_path(id, active, context, in_loop)?;
                    flow.running = next.running;
                    flow.broken = self.merge_paths(flow.broken, next.broken)?;
                    flow.continued = self.merge_paths(flow.continued, next.continued)?;
                }
                if let Some(scope) = scope {
                    use crate::symbolic::state::StorageId;
                    for path in [&mut flow.running, &mut flow.broken, &mut flow.continued]
                        .into_iter()
                        .flatten()
                    {
                        path.state
                            .locals
                            .retain(|id, _| self.design.variable(*id).scope != *scope);
                        path.state.batches.retain(|id, _| !matches!(id, StorageId::Variable(v) if self.design.variable(*v).scope == *scope));
                    }
                }
                return Ok(flow);
            }
            Statement::Break | Statement::Continue if !in_loop => {
                return Err(unsupported("break/continue outside for loop"));
            }
            Statement::Break => {
                return Ok(Flow {
                    broken: Some(path),
                    ..Flow::default()
                });
            }
            Statement::Continue => {
                return Ok(Flow {
                    continued: Some(path),
                    ..Flow::default()
                });
            }
            Statement::For {
                initializers,
                condition,
                steps,
                body,
            } => {
                let outer = self.loop_budget.is_none();
                self.loop_budget.get_or_insert(4096);
                let result =
                    self.execute_loop(path, initializers, *condition, steps, *body, context);
                if outer {
                    self.loop_budget = None;
                }
                return result;
            }
            Statement::VariableDecl(id) => {
                let variable = self.design.variable(*id);
                if variable.lifetime != VariableLifetime::Automatic && !self.call_local(*id) {
                    return Err(unsupported(format!(
                        "static procedural local {} requires persistent storage",
                        variable.name
                    )));
                }
                let value = if let Some(expr) = variable.initializer {
                    self.check_storage_assignment(&variable.ty, expr)?;
                    self.storage_expr(expr, state, context)?
                } else if let Some(probe) = &mut self.scratch_probe
                    && probe.candidates.contains(id)
                {
                    probe.entry_value(&mut self.formula, &variable.ty)?
                } else {
                    storage_default(&mut self.formula, &variable.ty)?
                };
                state.locals.insert(*id, value);
            }
            Statement::Expression(id) => match &self.design.expression(*id).kind {
                ExprKind::DiagnosticCall {
                    kind, arguments, ..
                } => {
                    if *kind == DiagnosticBuiltin::Fatal {
                        return Err(unsupported(
                            "procedural $fatal requires termination semantics",
                        ));
                    }
                    self.unordered_operands(arguments)?;
                    for &arg in arguments {
                        let effects = self.expression_effects(arg)?;
                        if effects.rtl_call
                            || effects.nondeterministic
                            || !effects.targets.is_empty()
                        {
                            if *kind == DiagnosticBuiltin::Strobe {
                                return Err(unsupported(
                                    "$strobe with side effects requires postponed scheduling",
                                ));
                            }
                            self.eval_expr(arg, state, context)?;
                        }
                    }
                }
                ExprKind::Assignment(a) => {
                    self.assignment(a, state, context, true)?;
                }
                _ => {
                    self.eval_expr(*id, state, context)?;
                }
            },
            Statement::If {
                check: UniquePriorityCheck::None,
                condition,
                then_branch,
                else_branch,
            } => {
                return self.execute_branches(
                    *condition,
                    Some(*then_branch),
                    *else_branch,
                    path,
                    context,
                    in_loop,
                );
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
            } if *condition == CaseCondition::Inside
                || matches!(
                    check,
                    UniquePriorityCheck::None | UniquePriorityCheck::Unique
                ) =>
            {
                let value = self.eval_expr(*subject, state, context)?;
                let mut remaining = path;
                let mut arms = Vec::new();
                let unique = matches!(
                    check,
                    UniquePriorityCheck::Unique | UniquePriorityCheck::Unique0
                );
                let mut selected = false;
                for item in items {
                    let matched = if *condition == CaseCondition::Inside {
                        let hit = self.matches_any(
                            value.clone(),
                            &item.matches,
                            &remaining.state,
                            context,
                        )?;
                        self.formula.is_true(hit)
                    } else {
                        let mut matched = self.formula.boolean(false);
                        for &label in &item.matches {
                            if !unique && matches!(matched.node(), Node::Bool(true)) {
                                break;
                            }
                            let InsideItem::Value(pattern) = label else {
                                return Err(unsupported("range label outside case inside"));
                            };
                            let pattern = if unique {
                                // Unique may evaluate later labels even after a match.
                                // TODO: Check overlaps and no match without a default as
                                // independent obligations, never as transition assumptions.
                                self.pure_expr(pattern, &remaining.state, context)?
                            } else {
                                let mut evaluated = (*remaining.state).clone();
                                let value = self.eval_expr(pattern, &mut evaluated, context)?;
                                // Once this item matched, later labels in the item are skipped.
                                *remaining.state =
                                    self.merge(matched.clone(), *remaining.state, evaluated)?;
                                value
                            };
                            let eq = self.formula.case_label_matches(
                                *condition,
                                value.clone(),
                                pattern,
                            )?;
                            matched = self.formula.or(matched, eq);
                        }
                        matched
                    };
                    if selected || matches!(matched.node(), Node::Bool(false)) {
                        continue;
                    }
                    selected = matches!(matched.node(), Node::Bool(true));
                    let parent = remaining.guard.clone();
                    let hit = self.formula.and(parent.clone(), matched.clone());
                    let miss = self.formula.not(matched.clone());
                    remaining.guard = self.formula.and(parent.clone(), miss);
                    if !matches!(hit.node(), Node::Bool(false)) {
                        let arm = Path {
                            guard: hit,
                            state: remaining.state.clone(),
                        };
                        arms.push((
                            parent,
                            matched,
                            self.execute_path(item.body, arm, context, in_loop)?,
                        ));
                    }
                    selected |= matches!(remaining.guard.node(), Node::Bool(false));
                    if selected && !unique {
                        break;
                    }
                }
                let mut flow = self.execute_arm(*default, remaining, context, in_loop)?;
                // Labels run forward; assemble the first-match mux backward.
                for (parent, matched, arm) in arms.into_iter().rev() {
                    flow = self.join_branches(parent, matched, arm, flow)?;
                }
                return Ok(flow);
            }
            other => return Err(unsupported(format!("unsupported step statement {other:?}"))),
        }
        Ok(Flow::running(path))
    }

    fn execute_loop(
        &mut self,
        mut current: Path,
        initializers: &[ExprId],
        condition: Option<ExprId>,
        steps: &[ExprId],
        body: StatementId,
        context: ExecutionContext,
    ) -> Result<Flow> {
        let parent = current.guard.clone();
        for &expr in initializers {
            self.eval_expr(expr, &mut current.state, context)?;
        }
        let mut broken = None;
        let remaining = loop {
            if let Some(id) = condition {
                let value = self.eval_expr(id, &mut current.state, context)?;
                match self.formula.is_true(value).node() {
                    Node::Bool(false) => break Some(current),
                    Node::Bool(true) => {}
                    _ => {
                        return Err(unsupported(
                            "symbolic for condition in this execution frame",
                        ));
                    }
                }
            }
            let budget = self.loop_budget.as_mut().unwrap();
            *budget = budget.checked_sub(1).ok_or_else(|| {
                unsupported("procedural for exceeds 4096 iterations across nested loops")
            })?;
            let flow = self.execute_path(body, current, context, true)?;
            broken = self.merge_paths(broken, flow.broken)?;
            let Some(surviving) = self.merge_paths(flow.running, flow.continued)? else {
                break None;
            };
            current = surviving;
            for &expr in steps {
                self.eval_expr(expr, &mut current.state, context)?;
            }
        };
        let mut exit = self
            .merge_paths(broken, remaining)?
            .expect("loop has an exit");
        exit.guard = parent;
        Ok(Flow::running(exit))
    }

    fn execute_arm(
        &mut self,
        id: Option<StatementId>,
        path: Path,
        context: ExecutionContext,
        in_loop: bool,
    ) -> Result<Flow> {
        if matches!(path.guard.node(), Node::Bool(false)) {
            return Ok(Flow::default());
        }
        match id {
            Some(id) => self.execute_path(id, path, context, in_loop),
            None => Ok(Flow::running(path)),
        }
    }

    fn execute_branches(
        &mut self,
        condition: ExprId,
        pass: Option<StatementId>,
        fail: Option<StatementId>,
        mut path: Path,
        context: ExecutionContext,
        in_loop: bool,
    ) -> Result<Flow> {
        let condition = self.eval_expr(condition, &mut path.state, context)?;
        let guard = self.formula.is_true(condition);
        if let Node::Bool(value) = *guard.node() {
            return self.execute_arm(if value { pass } else { fail }, path, context, in_loop);
        }
        let parent = path.guard.clone();
        let yes = Path {
            guard: self.formula.and(parent.clone(), guard.clone()),
            state: path.state.clone(),
        };
        let negated = self.formula.not(guard.clone());
        path.guard = self.formula.and(parent.clone(), negated);
        let yes = self.execute_arm(pass, yes, context, in_loop)?;
        let no = self.execute_arm(fail, path, context, in_loop)?;
        self.join_branches(parent, guard, yes, no)
    }

    fn join_branches(
        &mut self,
        parent: BoolTerm,
        selector: BoolTerm,
        yes: Flow,
        no: Flow,
    ) -> Result<Flow> {
        if yes.broken.is_none()
            && no.broken.is_none()
            && yes.continued.is_none()
            && no.continued.is_none()
        {
            // Total fall-through: keep the original compact mux, not its enclosing path predicate.
            let state = match (yes.running, no.running) {
                (Some(a), Some(b)) => Box::new(self.merge(selector, *a.state, *b.state)?),
                (Some(p), None) | (None, Some(p)) => p.state,
                (None, None) => return Ok(Flow::default()),
            };
            return Ok(Flow::running(Path {
                guard: parent,
                state,
            }));
        }
        Ok(Flow {
            running: self.merge_paths(yes.running, no.running)?,
            broken: self.merge_paths(yes.broken, no.broken)?,
            continued: self.merge_paths(yes.continued, no.continued)?,
        })
    }

    // Each input store is valid only under its guard. On the disjoint union,
    // selecting the first guard suffices for every component of SymState.
    fn merge_paths(&mut self, a: Option<Path>, b: Option<Path>) -> Result<Option<Path>> {
        match (a, b) {
            (Some(a), Some(b)) => Ok(Some(Path {
                guard: self.formula.or(a.guard.clone(), b.guard),
                state: Box::new(self.merge(a.guard, *a.state, *b.state)?),
            })),
            (None, path) | (path, None) => Ok(path),
        }
    }

    pub(super) fn merge(
        &mut self,
        guard: BoolTerm,
        yes: SymState,
        no: SymState,
    ) -> Result<SymState> {
        let mut out = SymState::default();
        let absent = self.formula.boolean(false);
        for &id in yes.starts.keys().chain(no.starts.keys()) {
            out.starts.entry(id).or_insert_with(|| {
                self.formula.ite(
                    guard.clone(),
                    yes.starts.get(&id).unwrap_or(&absent).clone(),
                    no.starts.get(&id).unwrap_or(&absent).clone(),
                )
            });
        }
        let not_guard = self.formula.not(guard.clone());
        out.observed_nbas = commits::merge(
            &mut self.formula,
            &guard,
            &not_guard,
            yes.observed_nbas,
            no.observed_nbas,
        );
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
            let ty = &self.design.signal(id).ty;
            let missing = storage_default(&mut self.formula, ty)?;
            let a = yes.signals.get(&id).unwrap_or(&missing);
            let b = no.signals.get(&id).unwrap_or(&missing);
            out.signals.insert(
                id,
                self.formula.logic_ite(guard.clone(), a.clone(), b.clone()),
            );
            let missing = assigned_constant(&mut self.formula, ty, false)?;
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
            match (&a[shared..], &b[shared..]) {
                // Same destination: select the queued value and its enable, not
                // two lists of writes. A priority case then adds one mux per arm.
                ([x], [y])
                    if x.address == y.address
                        && x.packed.low == y.packed.low
                        && x.packed.value.width == y.packed.value.width =>
                {
                    let address = x.address.clone();
                    let (x, y) = (&x.packed, &y.packed);
                    writes.push(StorageWrite {
                        address,
                        packed: PackedWrite {
                            low: x.low,
                            value: self.formula.logic_ite(
                                guard.clone(),
                                x.value.clone(),
                                y.value.clone(),
                            ),
                            guard: self.formula.ite(
                                guard.clone(),
                                x.guard.clone(),
                                y.guard.clone(),
                            ),
                        },
                    });
                }
                (yes, no) => {
                    for (branch, condition) in [(yes, guard.clone()), (no, not_guard.clone())] {
                        for write in branch {
                            let mut write = write.clone();
                            write.packed.guard =
                                self.formula.and(condition.clone(), write.packed.guard);
                            writes.push(write);
                        }
                    }
                }
            }
            out.pending.insert(id, writes);
        }
        use crate::symbolic::state::StorageId;
        for id in yes
            .batches
            .keys()
            .chain(no.batches.keys())
            .copied()
            .collect::<BTreeSet<_>>()
        {
            let (a, b, dest) = match id {
                StorageId::Signal(s) => (
                    yes.signals.get(&s),
                    no.signals.get(&s),
                    out.signals.get_mut(&s),
                ),
                StorageId::Variable(v) => (
                    yes.locals.get(&v),
                    no.locals.get(&v),
                    out.locals.get_mut(&v),
                ),
            };
            if let (Some(a), Some(b), Some(dest)) = (a, b, dest)
                && let Some(batch) = ArrayBatch::merge(
                    &mut self.formula,
                    &guard,
                    yes.batches.get(&id),
                    a,
                    no.batches.get(&id),
                    b,
                )
            {
                *dest = batch.result();
                out.batches.insert(id, batch);
            }
        }
        Ok(out)
    }
}
