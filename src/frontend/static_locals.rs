//! Give persistent block and function locals the same storage as RTL variables.
use super::*;

impl Lowerer {
    pub(super) fn add_static_slot(&mut self, id: VariableId) {
        let v = self.design.variable(id);
        let signal = self.design.add_signal(Signal {
            id: SignalId(0),
            name: v.name.clone(),
            scope: v.scope,
            ty: v.ty.clone(),
            kind: SignalKind::State,
            storage: SignalStorage::Variable {
                initializer: v.initializer,
                is_const: v.is_const,
            },
            source: v.source,
        });
        self.design.static_slots.insert(id, signal);
    }

    /// References (including sensitivity lists and later proof expressions)
    /// use the slot; declaration lowering still uses the lexical variable.
    pub(super) fn value_binding(&self, raw: u32, scope: ScopeId) -> Result<Binding> {
        let binding = self.binding(raw)?;
        if let Binding::Variable(id) = binding {
            self.check_function_local_scope(id, scope)?;
            if let Some(&signal) = self.design.static_slots.get(&id) {
                return Ok(Binding::Signal(signal));
            }
        }
        Ok(binding)
    }

    // Private scratch and input formals can be projected out only when no other
    // scope observes them. Reject hierarchical uses rather than lose that state.
    pub(super) fn check_function_local_scope(&self, id: VariableId, scope: ScopeId) -> Result<()> {
        let v = self.design.variable(id);
        if let Some(owner) = self.design.enclosing_function(v.scope)
            && Some(owner) != self.design.enclosing_function(scope)
        {
            return Err(FrontendError(format!(
                "external reference to function local {}",
                v.name
            )));
        }
        Ok(())
    }

    pub(super) fn materialize_static_locals(&mut self) {
        let mut private = HashSet::new();
        for f in self.design.functions() {
            let mut defined: HashSet<_> = f.arguments.iter().map(|a| a.variable).collect();
            if let Some(body) = f.body {
                prefix_writes(&self.design, body, &mut defined);
            }
            private.extend(defined);
            // The executor only accepts explicit, total returns. The implicit
            // result slot is not a saved value for that subset.
            private.extend(f.return_variable);
        }
        private.retain(|&v| self.design.variable(v).lifetime == VariableLifetime::Static);
        self.design.call_scratch.extend(private);
        let newly_private = crate::symbolic::transition::infer_call_scratch(&self.design);
        self.design.call_scratch.extend(newly_private);
        for v in self.design.variables().to_vec() {
            if v.lifetime != VariableLifetime::Static
                || self.design.enclosing_function(v.scope).is_none()
            {
                continue;
            }
            if self.design.call_scratch.contains(&v.id) {
                continue;
            }
            self.add_static_slot(v.id);
        }
        let shared = &self.design.static_slots;
        if shared.is_empty() {
            return;
        }
        for expr in &mut self.design.expressions {
            match &mut expr.kind {
                ExprKind::Variable(id) if shared.contains_key(id) => {
                    expr.kind = ExprKind::Signal(shared[id])
                }
                ExprKind::Assignment(a) => promote(&mut a.target, shared),
                ExprKind::Update { target, .. } => promote(target, shared),
                _ => {}
            }
        }
        for statement in &mut self.design.statements {
            if let Statement::VariableDecl(id) = statement
                && shared.contains_key(id)
            {
                *statement = Statement::Empty;
            }
        }
    }
}

// A sufficient, not necessary, test: a whole blocking overwrite on entry,
// before any possible observation of its old value. Stop at unfamiliar effects.
fn prefix_writes(d: &Design, id: StatementId, defined: &mut HashSet<VariableId>) -> bool {
    match d.statement(id) {
        Statement::Empty => true,
        Statement::VariableDecl(v) => d.variable(*v).initializer.is_none(),
        Statement::Block {
            kind: StatementBlockKind::Sequential,
            statements,
            ..
        } => statements.iter().all(|&s| prefix_writes(d, s, defined)),
        Statement::Expression(e) => {
            if let ExprKind::Assignment(a) = &d.expression(*e).kind
                && a.kind == AssignmentKind::Blocking
                && !a.compound
                && a.timing.is_none()
                && let LValue::Variable(v) = a.target
                && d.variable(v).initializer.is_none()
                && private_value(d, a.value, defined)
            {
                defined.insert(v);
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

fn private_value(d: &Design, id: ExprId, defined: &HashSet<VariableId>) -> bool {
    match &d.expression(id).kind {
        ExprKind::Variable(v) => defined.contains(v),
        ExprKind::Constant(_) => true,
        ExprKind::Unary { operand: v, .. }
        | ExprKind::Cast { value: v, .. }
        | ExprKind::Member { value: v, .. } => private_value(d, *v, defined),
        ExprKind::Binary { left, right, .. } => {
            private_value(d, *left, defined) && private_value(d, *right, defined)
        }
        ExprKind::Concat(parts) => parts.iter().all(|&v| private_value(d, v, defined)),
        _ => false,
    }
}

fn promote(target: &mut LValue, shared: &std::collections::BTreeMap<VariableId, SignalId>) {
    match target {
        LValue::Variable(id) if shared.contains_key(id) => *target = LValue::Signal(shared[id]),
        LValue::Member { value, .. }
        | LValue::RangeSelect { value, .. }
        | LValue::ElementSelect { value, .. } => promote(value, shared),
        LValue::Concat(parts) => parts.iter_mut().for_each(|p| promote(p, shared)),
        LValue::StreamingConcat(stream) => stream
            .streams
            .iter_mut()
            .for_each(|s| promote(&mut s.operand, shared)),
        _ => {}
    }
}
