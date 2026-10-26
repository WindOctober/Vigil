use super::{PropertyId, ScopeId, SourceSpan, StatementId, TemporalId};

/// Concurrent assertion directives; blocking `expect` belongs to the statement tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PropertyKind {
    Assert,
    Assume,
    CoverProperty,
    CoverSequence,
    Restrict,
}

/// Optional assertion action statements, not part of the temporal expression.
/// Legality of actions for each assertion kind is established by the frontend.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct AssertionActionBlock {
    pub pass: Option<StatementId>,
    pub fail: Option<StatementId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImmediateAssertionKind {
    Assert,
    Assume,
    Cover,
}

/// Preserves simple, `#0`, and `final` immediate assertion forms.
/// Scheduling their evaluation and actions is an execution-layer responsibility.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImmediateAssertionTiming {
    Simple,
    Deferred,
    Final,
}

/// A static concurrent assertion item owned by a design scope.
/// Procedural concurrent assertions and `expect` retain their execution position
/// in `Statement` instead of being registered as static properties.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Property {
    pub id: PropertyId,
    pub name: String,
    pub scope: ScopeId,
    pub kind: PropertyKind,
    /// Includes clocking and disable wrappers in their original nesting order.
    pub expression: TemporalId,
    pub actions: AssertionActionBlock,
    pub source: Option<SourceSpan>,
}
