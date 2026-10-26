use super::{PropertyId, ScopeId, SourceSpan, TemporalId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PropertyKind {
    Assert,
    Assume,
    CoverProperty,
    CoverSequence,
    Restrict,
    Expect,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Property {
    pub id: PropertyId,
    pub name: String,
    pub scope: ScopeId,
    pub kind: PropertyKind,
    /// Includes clocking and disable wrappers in their original nesting order.
    pub expression: TemporalId,
    pub source: Option<SourceSpan>,
}
