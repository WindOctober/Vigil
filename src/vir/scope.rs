use super::{ScopeId, SourceSpan};

/// Lexical scopes after elaboration; generate scopes represent selected instances.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopeKind {
    Root,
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
}

impl ScopeId {
    pub const ROOT: Self = Self(0);
}
