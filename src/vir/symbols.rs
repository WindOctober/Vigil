use super::{ExprId, ScopeId, SignalId, SourceSpan, VariableId, VariableLifetime, VirType};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SignalKind {
    Input,
    Output,
    State,
    Wire,
    Auxiliary,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Signal {
    pub id: SignalId,
    pub name: String,
    pub scope: ScopeId,
    pub ty: VirType,
    pub kind: SignalKind,
    pub source: Option<SourceSpan>,
}

/// Function formals, return variables, and block-local declarations.
/// A VariableId identifies a declaration, not an automatic invocation's storage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Variable {
    pub id: VariableId,
    pub name: String,
    pub scope: ScopeId,
    pub ty: VirType,
    pub lifetime: VariableLifetime,
    pub is_const: bool,
    pub initializer: Option<ExprId>,
    pub source: Option<SourceSpan>,
}
