//! Conditional matching and check qualifiers, following Slang's statement model.

/// Comparison mode for ordinary expression-based case items.
/// `case inside` and pattern matching require additional item representations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CaseCondition {
    /// Ordinary `case`: compare all four-state bits exactly.
    Normal,
    /// `casex`: X and Z bits in either operand act as wildcards.
    WildcardXOrZ,
    /// `casez`: Z bits in either operand act as wildcards.
    WildcardJustZ,
}

/// Source check qualifier for a conditional or case statement.
/// These are not implicit assumptions that permit dropping unmatched behavior.
/// Checking violations and scheduling diagnostics belong to execution semantics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UniquePriorityCheck {
    None,
    /// Require exactly one matching branch, accounting for any default/else arm.
    Unique,
    /// Require at most one matching branch.
    Unique0,
    /// Require a matching branch, accounting for any default/else arm.
    Priority,
}
