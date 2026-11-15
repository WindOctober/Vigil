use super::{
    ContinuousAssignId, FunctionId, InstanceId, ModuleId, PackageId, ProcessId, PropertyId,
    ScopeId, SignalId, SourceSpan, VariableId,
};

/// Direct lexical members. Storage remains in Design's typed arenas.
/// Insertion order is structural, not a procedural execution order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopeMember {
    Package(PackageId),
    Module(ModuleId),
    Instance(InstanceId),
    Function(FunctionId),
    Scope(ScopeId),
    Signal(SignalId),
    Variable(VariableId),
    Process(ProcessId),
    Property(PropertyId),
    ContinuousAssign(ContinuousAssignId),
}

/// Lexical scopes after elaboration; generate scopes represent selected instances.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopeKind {
    Root,
    Package,
    ModuleInstance,
    Function,
    Block,
    Generate,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Scope {
    pub id: ScopeId,
    pub name: String,
    pub parent: Option<ScopeId>,
    pub kind: ScopeKind,
    pub source: Option<SourceSpan>,
    pub(super) members: Vec<ScopeMember>,
}

impl Scope {
    /// Direct members only; child instance and function bodies are separate scopes.
    pub fn members(&self) -> &[ScopeMember] {
        &self.members
    }
}

impl ScopeId {
    pub const ROOT: Self = Self(0);
}
