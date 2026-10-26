use super::{
    AssignmentKind, ContinuousAssign, ContinuousAssignId, Expr, ExprId, ExprKind, Function,
    FunctionId, InstanceId, ModuleDefinition, ModuleId, ModuleInstance, Process, ProcessId,
    Property, PropertyId, Scope, ScopeId, ScopeKind, Signal, SignalId, Statement, StatementId,
    TemporalExpr, TemporalId, TimingControl, TimingId, Variable, VariableId, VariableLifetime,
    VirType,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Design {
    pub name: String,
    pub scopes: Vec<Scope>,
    pub modules: Vec<ModuleDefinition>,
    pub instances: Vec<ModuleInstance>,
    pub functions: Vec<Function>,
    pub variables: Vec<Variable>,
    pub signals: Vec<Signal>,
    pub timings: Vec<TimingControl>,
    pub expressions: Vec<Expr>,
    pub statements: Vec<Statement>,
    pub temporals: Vec<TemporalExpr>,
    /// Concurrent design members, associated with scopes rather than statement order.
    pub processes: Vec<Process>,
    pub properties: Vec<Property>,
    pub continuous_assignments: Vec<ContinuousAssign>,
}

impl Design {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            scopes: vec![Scope {
                id: ScopeId::ROOT,
                name: String::new(),
                parent: None,
                kind: ScopeKind::Root,
                source: None,
            }],
            modules: Vec::new(),
            instances: Vec::new(),
            functions: Vec::new(),
            variables: Vec::new(),
            signals: Vec::new(),
            timings: Vec::new(),
            expressions: Vec::new(),
            statements: Vec::new(),
            temporals: Vec::new(),
            processes: Vec::new(),
            properties: Vec::new(),
            continuous_assignments: Vec::new(),
        }
    }

    pub fn add_signal(&mut self, mut signal: Signal) -> SignalId {
        self.scope(signal.scope);
        signal.id = SignalId(self.signals.len() as u32);
        let id = signal.id;
        self.signals.push(signal);
        id
    }

    pub fn add_timing(&mut self, timing: TimingControl) -> TimingId {
        let id = TimingId(u32::try_from(self.timings.len()).expect("timing arena exceeds u32"));
        self.timings.push(timing);
        id
    }

    pub fn add_expr(&mut self, expression: Expr) -> ExprId {
        let id = ExprId(self.expressions.len() as u32);
        self.expressions.push(expression);
        id
    }

    pub fn add_statement(&mut self, statement: Statement) -> StatementId {
        let id = StatementId(self.statements.len() as u32);
        self.statements.push(statement);
        id
    }

    /// Register a driver independently of procedural statement order.
    pub fn add_continuous_assign(&mut self, mut driver: ContinuousAssign) -> ContinuousAssignId {
        let mut scope = self.scope(driver.scope);
        // Generate blocks can nest but must ultimately belong to a module instance.
        while scope.kind == ScopeKind::Generate {
            scope = self.scope(scope.parent.expect("generate scope requires a parent"));
        }
        assert_eq!(
            scope.kind,
            ScopeKind::ModuleInstance,
            "continuous assignment requires a module or module-generate scope"
        );
        match &self.expression(driver.assignment).kind {
            ExprKind::Assignment(assignment) => {
                assert!(
                    assignment.kind == AssignmentKind::Blocking
                        && assignment.op.is_none()
                        && assignment.timing.is_none(),
                    "continuous driver requires a plain untimed assignment expression"
                );
            }
            _ => panic!("continuous driver requires an assignment expression"),
        }
        let id = ContinuousAssignId(
            u32::try_from(self.continuous_assignments.len())
                .expect("continuous assignment arena exceeds u32"),
        );
        driver.id = id;
        self.continuous_assignments.push(driver);
        id
    }

    pub fn continuous_assign(&self, id: ContinuousAssignId) -> &ContinuousAssign {
        &self.continuous_assignments[id.0 as usize]
    }

    pub fn add_temporal(&mut self, expression: TemporalExpr) -> TemporalId {
        let id = TemporalId(self.temporals.len() as u32);
        self.temporals.push(expression);
        id
    }

    pub fn add_process(&mut self, mut process: Process) -> ProcessId {
        self.scope(process.scope);
        process.id = ProcessId(self.processes.len() as u32);
        let id = process.id;
        self.processes.push(process);
        id
    }

    pub fn add_property(&mut self, mut property: Property) -> PropertyId {
        self.scope(property.scope);
        property.id = PropertyId(self.properties.len() as u32);
        let id = property.id;
        self.properties.push(property);
        id
    }

    pub fn expression(&self, id: ExprId) -> &Expr {
        &self.expressions[id.0 as usize]
    }

    pub fn statement(&self, id: StatementId) -> &Statement {
        &self.statements[id.0 as usize]
    }

    pub fn temporal(&self, id: TemporalId) -> &TemporalExpr {
        &self.temporals[id.0 as usize]
    }

    pub fn timing(&self, id: TimingId) -> &TimingControl {
        &self.timings[id.0 as usize]
    }

    /// Allocate a child scope. Slang remains responsible for resolving names.
    pub fn add_scope(
        &mut self,
        parent: ScopeId,
        kind: ScopeKind,
        name: impl Into<String>,
    ) -> ScopeId {
        self.scope(parent);
        assert_ne!(kind, ScopeKind::Root, "the design already has a root scope");
        let id = ScopeId(u32::try_from(self.scopes.len()).expect("scope arena exceeds u32"));
        self.scopes.push(Scope {
            id,
            name: name.into(),
            parent: Some(parent),
            kind,
            source: None,
        });
        id
    }

    pub fn add_module(&mut self, name: impl Into<String>) -> ModuleId {
        let id = ModuleId(u32::try_from(self.modules.len()).expect("module arena exceeds u32"));
        self.modules.push(ModuleDefinition {
            id,
            name: name.into(),
            source: None,
        });
        id
    }

    /// Allocate a distinct elaborated body for each instance, even for one definition.
    pub fn add_instance(
        &mut self,
        definition: ModuleId,
        parent: ScopeId,
        name: impl Into<String>,
    ) -> InstanceId {
        self.module(definition);
        let scope = self.add_scope(parent, ScopeKind::ModuleInstance, name);
        let id =
            InstanceId(u32::try_from(self.instances.len()).expect("instance arena exceeds u32"));
        self.instances.push(ModuleInstance {
            id,
            definition,
            scope,
            parameters: Vec::new(),
            ports: Vec::new(),
            source: None,
        });
        id
    }

    /// Reserve a function before lowering its body, permitting forward and recursive calls.
    /// Non-void functions receive a scoped implicit result variable, as in Slang.
    pub fn add_function(
        &mut self,
        parent: ScopeId,
        name: impl Into<String>,
        return_type: VirType,
        lifetime: VariableLifetime,
    ) -> FunctionId {
        let name = name.into();
        let scope = self.add_scope(parent, ScopeKind::Function, name.clone());
        let return_variable = if return_type == VirType::Void {
            None
        } else {
            Some(self.add_variable(Variable {
                id: VariableId(0),
                name: name.clone(),
                scope,
                ty: return_type.clone(),
                lifetime,
                is_const: false,
                initializer: None,
                source: None,
            }))
        };
        let id =
            FunctionId(u32::try_from(self.functions.len()).expect("function arena exceeds u32"));
        self.functions.push(Function {
            id,
            name,
            scope,
            return_type,
            return_variable,
            default_lifetime: lifetime,
            arguments: Vec::new(),
            body: None,
            source: None,
        });
        id
    }

    pub fn add_variable(&mut self, mut variable: Variable) -> VariableId {
        self.scope(variable.scope);
        let id =
            VariableId(u32::try_from(self.variables.len()).expect("variable arena exceeds u32"));
        variable.id = id;
        self.variables.push(variable);
        id
    }

    pub fn scope(&self, id: ScopeId) -> &Scope {
        &self.scopes[id.0 as usize]
    }
    pub fn module(&self, id: ModuleId) -> &ModuleDefinition {
        &self.modules[id.0 as usize]
    }
    pub fn instance(&self, id: InstanceId) -> &ModuleInstance {
        &self.instances[id.0 as usize]
    }
    pub fn function(&self, id: FunctionId) -> &Function {
        &self.functions[id.0 as usize]
    }
    pub fn variable(&self, id: VariableId) -> &Variable {
        &self.variables[id.0 as usize]
    }
}
