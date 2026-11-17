//! Fixed verification tasks, coverage checks, and shared proof machinery.
mod coverage;
pub(crate) mod observers;
pub mod outcome;
pub mod rank;
pub mod region;
pub mod step;
pub mod task;
pub use coverage::{
    Check, CoverageReport, Frame, Obligation, SignalValue, Verdict, verify_coverage,
    verify_coverage_in_domain,
};
pub use observers::ProofValue;

use crate::abstraction::Graph;
use crate::initialization::InitialState;
use crate::solver::{Error, Portfolio, Result};
use crate::symbolic::transition::{
    ClockingInfo, Initialization, InputDomain, NetSemantics, TransitionOptions, TransitionSystem,
};
use crate::vir::Design;

#[derive(Clone, Debug)]
pub struct Report {
    pub input_domain: InputDomain,
    pub net_semantics: NetSemantics,
    pub verdict: Verdict,
    pub initial_state: InitialState,
    pub clocking: Option<ClockingInfo>,
    pub initialization: Option<Initialization>,
    pub persistent_assumptions: Vec<String>,
    pub sampled_assumptions: Vec<String>,
    pub checks: Vec<Check>,
}

/// Construct the source initial boundary, then discharge the coverage obligations.
/// Supply the paired design and graph from one `lower_with_model` result.
pub fn verify(
    design: &Design,
    graph: &Graph,
    initial_state: InitialState,
    clocks: &[crate::symbolic::transition::ClockSpec],
    options: TransitionOptions,
    solver: &Portfolio,
) -> Result<Report> {
    let mut expressions = graph.state_expressions();
    expressions.extend_from_slice(initial_state.expressions());
    let mut system = TransitionSystem::with_options(design, &expressions, options)
        .map_err(|e| Error(format!("transition construction: {e}")))?;
    system
        .schedule_clocks(design, clocks)
        .map_err(|e| Error(e.to_string()))?;
    let options = initial_state.options(graph.contract().assumptions.iter().map(|c| c.expression));
    let initial = system
        .initial_state(design, &options)
        .map_err(|e| Error(format!("initial-state construction: {e}")))?;
    let coverage = verify_coverage(design, graph, &mut system, initial.predicate, solver)?;
    Ok(Report {
        net_semantics: system.net_semantics.clone(),
        input_domain: system.input_domain,
        verdict: coverage.verdict,
        initial_state,
        clocking: system.clocking_info(design),
        initialization: Some(initial.information),
        persistent_assumptions: coverage.persistent_assumptions,
        sampled_assumptions: coverage.sampled_assumptions,
        checks: coverage.checks,
    })
}
