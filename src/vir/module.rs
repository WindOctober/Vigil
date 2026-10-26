//! Module identity and elaborated instance bodies, following Slang's
//! DefinitionSymbol / InstanceSymbol / InstanceBodySymbol separation.

use super::{ExprId, InstanceId, LValue, ModuleId, ScopeId, SignalId, SourceSpan, VirType};

/// Source-level identity only. Parameterized syntax is owned by Slang, not VIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleDefinition {
    pub id: ModuleId,
    pub name: String,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PortDirection {
    Input,
    Output,
    InOut,
    Ref,
}

/// Bound actuals in the enclosing instance. `None` on a port denotes no actual.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PortConnection {
    Input(ExprId),
    Output(LValue),
    InOut(LValue),
    Ref(LValue),
}

/// Simple signal ports; interface and composite ports are not represented here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModulePort {
    pub name: String,
    pub direction: PortDirection,
    pub internal: SignalId,
    pub connection: Option<PortConnection>,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParameterValue {
    /// Resolved constant expression; not a runtime input.
    Value(ExprId),
    Type(VirType),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Parameter {
    pub name: String,
    pub value: ParameterValue,
    pub is_local: bool,
    pub source: Option<SourceSpan>,
}

/// Each instance owns a distinct elaborated scope, including specialized functions.
/// Signals, continuous drivers, processes, properties, and nested scopes refer
/// to this scope by ID.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleInstance {
    pub id: InstanceId,
    pub definition: ModuleId,
    pub scope: ScopeId,
    pub parameters: Vec<Parameter>,
    /// Declaration order is preserved; named connections are resolved by Slang.
    pub ports: Vec<ModulePort>,
    pub source: Option<SourceSpan>,
}
