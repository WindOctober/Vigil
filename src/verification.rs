//! Conditional coverage of a predicate graph over concrete RTL transitions.
mod coverage;
pub use coverage::{
    Check, CoverageReport, Frame, Obligation, SignalValue, Verdict, verify_coverage,
};
