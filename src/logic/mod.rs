//! Temporal formulas and proof planning, independent of RTL progress checking.
//! A logical plan is not a proof and does not select a hardware checker.
pub mod agent;
pub mod cancellation;
pub mod history;
pub mod ltl;
pub mod nuxmv;
pub mod reactivity;
pub mod reduction;
pub mod sequence;
pub mod source;
pub mod spot;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClockAssumption {
    pub clock: String,
    pub assumptions: ltl::Ltl,
}

/// Host-owned formulas, separated by sampling trace. A certificate may rewrite
/// these formulas, but cannot supply the source target or its environment.
#[derive(Clone, Debug)]
pub struct Contract {
    pub clock_assumptions: Vec<ClockAssumption>,
    pub target: ltl::Ltl,
    pub assumptions: ltl::Ltl,
}

impl Contract {
    pub fn atoms(&self) -> std::collections::BTreeSet<String> {
        let mut atoms = self.target.atoms();
        atoms.extend(self.assumptions.atoms());
        atoms
    }
}
