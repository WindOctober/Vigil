use super::{
    AssignmentKind, ContinuousAssign, ContinuousAssignId, Expr, ExprId, ExprKind, FormalArgument,
    Function, FunctionId, InstanceId, InstanceMembers, ModuleDefinition, ModuleId, ModuleInstance,
    ModulePort, Package, PackageId, Parameter, ParameterValue, Process, ProcessId, Property,
    PropertyId, Scope, ScopeId, ScopeKind, ScopeMember, Signal, SignalId, SignalStorage, Statement,
    StatementId, TemporalExpr, TemporalId, TimingControl, TimingId, TypeAlias, Variable,
    VariableId, VariableLifetime, VirType,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Design {
    pub name: String,
    pub(crate) source_files: Vec<String>,
    scopes: Vec<Scope>,
    modules: Vec<ModuleDefinition>,
    packages: Vec<Package>,
    instances: Vec<ModuleInstance>,
    functions: Vec<Function>,
    model_functions: Vec<FunctionId>,
    observation_variables: Vec<VariableId>,
    variables: Vec<Variable>,
    pub(crate) call_scratch: std::collections::BTreeSet<VariableId>,
    /// Canonical transition storage for a static local declaration.
    pub(crate) static_slots: std::collections::BTreeMap<VariableId, SignalId>,
    signals: Vec<Signal>,
    pub timings: Vec<TimingControl>,
    pub expressions: Vec<Expr>,
    pub statements: Vec<Statement>,
    pub temporals: Vec<TemporalExpr>,
    /// Concurrent design members, associated with scopes rather than statement order.
    processes: Vec<Process>,
    properties: Vec<Property>,
    continuous_assignments: Vec<ContinuousAssign>,
}

impl Design {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            source_files: Vec::new(),
            scopes: vec![Scope {
                id: ScopeId::ROOT,
                name: String::new(),
                parent: None,
                kind: ScopeKind::Root,
                source: None,
                members: Vec::new(),
            }],
            modules: Vec::new(),
            packages: Vec::new(),
            instances: Vec::new(),
            functions: Vec::new(),
            model_functions: Vec::new(),
            observation_variables: Vec::new(),
            variables: Vec::new(),
            call_scratch: Default::default(),
            static_slots: Default::default(),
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
        let owner = signal.scope;
        self.signals.push(signal);
        self.scopes[owner.0 as usize]
            .members
            .push(ScopeMember::Signal(id));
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

    /// Resolve a static member's instance without crossing a child instance boundary.
    pub fn instance_scope(&self, scope: ScopeId) -> Option<ScopeId> {
        let mut scope = self.scope(scope);
        while scope.kind == ScopeKind::Generate {
            scope = self.scope(scope.parent?);
        }
        (scope.kind == ScopeKind::ModuleInstance).then_some(scope.id)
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
                        && !assignment.compound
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
        let owner = driver.scope;
        self.continuous_assignments.push(driver);
        self.scopes[owner.0 as usize]
            .members
            .push(ScopeMember::ContinuousAssign(id));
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
        let owner = process.scope;
        self.processes.push(process);
        self.scopes[owner.0 as usize]
            .members
            .push(ScopeMember::Process(id));
        id
    }

    pub fn add_property(&mut self, mut property: Property) -> PropertyId {
        self.scope(property.scope);
        property.id = PropertyId(self.properties.len() as u32);
        let id = property.id;
        let owner = property.scope;
        self.properties.push(property);
        self.scopes[owner.0 as usize]
            .members
            .push(ScopeMember::Property(id));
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
        assert!(
            matches!(kind, ScopeKind::Block | ScopeKind::Generate),
            "module, package and function scopes must be created with their owning declarations"
        );
        let id = self.allocate_scope(parent, kind, name);
        self.scopes[parent.0 as usize]
            .members
            .push(ScopeMember::Scope(id));
        id
    }

    fn allocate_scope(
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
            members: Vec::new(),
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
        self.scopes[ScopeId::ROOT.0 as usize]
            .members
            .push(ScopeMember::Module(id));
        id
    }

    pub fn add_package(
        &mut self,
        name: impl Into<String>,
        default_lifetime: VariableLifetime,
        source: Option<super::SourceSpan>,
    ) -> PackageId {
        let name = name.into();
        let scope = self.allocate_scope(ScopeId::ROOT, ScopeKind::Package, name.clone());
        self.scopes[scope.0 as usize].source = source;
        let id = PackageId(u32::try_from(self.packages.len()).expect("package arena exceeds u32"));
        self.packages.push(Package {
            id,
            name,
            scope,
            default_lifetime,
            source,
            parameters: Vec::new(),
            type_aliases: Vec::new(),
        });
        self.scopes[ScopeId::ROOT.0 as usize]
            .members
            .push(ScopeMember::Package(id));
        id
    }

    pub fn package(&self, id: PackageId) -> &Package {
        &self.packages[id.0 as usize]
    }

    pub fn packages(&self) -> &[Package] {
        &self.packages
    }

    pub fn set_package_declarations(
        &mut self,
        id: PackageId,
        parameters: Vec<Parameter>,
        type_aliases: Vec<TypeAlias>,
    ) {
        self.packages[id.0 as usize].parameters = parameters;
        self.packages[id.0 as usize].type_aliases = type_aliases;
    }

    /// Allocate a distinct elaborated body for each instance, even for one definition.
    pub fn add_instance(
        &mut self,
        definition: ModuleId,
        parent: ScopeId,
        name: impl Into<String>,
    ) -> InstanceId {
        self.module(definition);
        let scope = self.allocate_scope(parent, ScopeKind::ModuleInstance, name);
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
        self.scopes[parent.0 as usize]
            .members
            .push(ScopeMember::Instance(id));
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
        let scope = self.allocate_scope(parent, ScopeKind::Function, name.clone());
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
        self.scopes[parent.0 as usize]
            .members
            .push(ScopeMember::Function(id));
        id
    }

    pub fn add_variable(&mut self, mut variable: Variable) -> VariableId {
        self.scope(variable.scope);
        let id =
            VariableId(u32::try_from(self.variables.len()).expect("variable arena exceeds u32"));
        variable.id = id;
        let owner = variable.scope;
        self.variables.push(variable);
        self.scopes[owner.0 as usize]
            .members
            .push(ScopeMember::Variable(id));
        id
    }

    pub fn scope(&self, id: ScopeId) -> &Scope {
        &self.scopes[id.0 as usize]
    }

    pub(crate) fn enclosing_function(&self, scope: ScopeId) -> Option<ScopeId> {
        std::iter::successors(Some(scope), |&s| self.scope(s).parent)
            .find(|&s| self.scope(s).kind == ScopeKind::Function)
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

    pub(crate) fn bind_variable_initializer(&mut self, id: VariableId, initializer: ExprId) {
        self.variables[id.0 as usize].initializer = Some(initializer);
    }

    /// Instance-local members, recursively including generate scopes only.
    pub fn instance_members(&self, id: InstanceId) -> InstanceMembers<'_> {
        InstanceMembers::new(self, id)
    }

    pub fn top_instances(&self) -> impl Iterator<Item = InstanceId> + '_ {
        self.scope(ScopeId::ROOT)
            .members()
            .iter()
            .filter_map(|member| match member {
                ScopeMember::Instance(id) => Some(*id),
                _ => None,
            })
    }

    // Read-only arena access prevents callers from changing ownership behind the index.
    pub fn scopes(&self) -> &[Scope] {
        &self.scopes
    }
    pub fn modules(&self) -> &[ModuleDefinition] {
        &self.modules
    }
    pub fn instances(&self) -> &[ModuleInstance] {
        &self.instances
    }
    pub fn functions(&self) -> &[Function] {
        &self.functions
    }
    pub(crate) fn mark_model_function(&mut self, id: FunctionId) {
        self.model_functions.push(id);
    }
    pub(crate) fn is_model_function(&self, id: FunctionId) -> bool {
        self.model_functions.contains(&id)
    }
    /// Read-only proof aliases, never hardware storage or local initializers.
    pub(crate) fn mark_observation(&mut self, id: VariableId) {
        self.observation_variables.push(id);
    }

    pub fn observation_variables(&self) -> &[VariableId] {
        &self.observation_variables
    }

    pub fn variables(&self) -> &[Variable] {
        &self.variables
    }
    pub fn signals(&self) -> &[Signal] {
        &self.signals
    }
    pub fn processes(&self) -> &[Process] {
        &self.processes
    }
    pub fn properties(&self) -> &[Property] {
        &self.properties
    }
    pub fn continuous_assignments(&self) -> &[ContinuousAssign] {
        &self.continuous_assignments
    }
    pub fn signal(&self, id: SignalId) -> &Signal {
        &self.signals[id.0 as usize]
    }

    /// Bind a declaration initializer after signal identities have been allocated.
    /// Net declaration assignments must instead be registered as continuous drivers.
    pub fn set_signal_initializer(&mut self, id: SignalId, initializer: ExprId) {
        self.expression(initializer);
        match &mut self.signals[id.0 as usize].storage {
            SignalStorage::Variable {
                initializer: value, ..
            } => *value = Some(initializer),
            SignalStorage::Net(_) => {
                panic!("net declaration assignments require a continuous driver")
            }
        }
    }
    pub fn process(&self, id: ProcessId) -> &Process {
        &self.processes[id.0 as usize]
    }
    pub fn property(&self, id: PropertyId) -> &Property {
        &self.properties[id.0 as usize]
    }

    pub fn set_function_body(&mut self, id: FunctionId, body: StatementId) {
        self.statement(body);
        self.functions[id.0 as usize].body = Some(body);
    }

    /// Check declaration ownership; argument type/direction legality remains a frontend concern.
    pub fn set_function_arguments(&mut self, id: FunctionId, arguments: Vec<FormalArgument>) {
        let scope = self.function(id).scope;
        let mut seen = std::collections::HashSet::new();
        for argument in &arguments {
            assert_eq!(
                self.variable(argument.variable).scope,
                scope,
                "formal belongs to another scope"
            );
            assert!(
                seen.insert(argument.variable),
                "duplicate formal declaration"
            );
            if let Some(default) = argument.default {
                self.expression(default);
            }
        }
        self.functions[id.0 as usize].arguments = arguments;
    }

    pub fn set_instance_parameters(&mut self, id: InstanceId, parameters: Vec<Parameter>) {
        for parameter in &parameters {
            if let ParameterValue::Value(value) = &parameter.value {
                self.expression(*value);
            }
        }
        self.instances[id.0 as usize].parameters = parameters;
    }

    /// Simple port declarations refer to signals in the instance's own body scope.
    pub fn set_instance_ports(&mut self, id: InstanceId, ports: Vec<ModulePort>) {
        let scope = self.instance(id).scope;
        for port in &ports {
            assert_eq!(
                self.signal(port.internal).scope,
                scope,
                "port signal belongs to another scope"
            );
        }
        self.instances[id.0 as usize].ports = ports;
    }
}
