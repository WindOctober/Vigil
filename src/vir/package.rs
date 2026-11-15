//! Shared package declarations after Slang name resolution (IEEE 1800, Clause 26).
use super::{PackageId, Parameter, ScopeId, SourceSpan, VariableLifetime, VirType};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypeAlias {
    pub name: String,
    pub ty: VirType,
    pub source: Option<SourceSpan>,
}

/// One package per design, not one copy per importing module instance.
/// Imports and re-exports resolve to the original member IDs during lowering.
/// Functions and shared storage are indexed by this package's lexical scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Package {
    pub id: PackageId,
    pub name: String,
    pub scope: ScopeId,
    /// Default subroutine lifetime; package-level variables remain static.
    pub default_lifetime: VariableLifetime,
    pub parameters: Vec<Parameter>,
    pub type_aliases: Vec<TypeAlias>,
    pub source: Option<SourceSpan>,
}
