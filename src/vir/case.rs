//! Conditional matching and check qualifiers, following Slang's statement model.

/// Comparison mode for expression-based case items (not `case matches`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CaseCondition {
    /// Ordinary `case`: compare all four-state bits exactly.
    Normal,
    /// Integral set membership: only definite matches select an arm.
    Inside,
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
