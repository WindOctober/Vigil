//! Typed symbolic valuations, four-state formulas, and restricted RTL transitions.
//! Shared formulas are submitted through the native solver portfolio.
//!
//! A valuation is not a reachable-state invariant. Declaration initialization is
//! not reset execution, time-zero settling, or the complete initial-state relation.
//! Rust equality compares representations and symbol identities; it does not
//! implement SystemVerilog equality or discharge a solver equality constraint.

pub(crate) mod auxiliary;
pub(crate) mod eval;
pub mod formula;
mod initialization;
pub mod logic;
mod state;
pub(crate) use state::qualified_name;
pub mod transition;
mod value;

pub use initialization::{DeclarationInitialization, Initializer, VariableInitialization};
pub use state::{State, StorageId, Symbol};
pub use value::{Value, ValueKind};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicError(pub String);

impl std::fmt::Display for SymbolicError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for SymbolicError {}

type Result<T> = std::result::Result<T, SymbolicError>;
