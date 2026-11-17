//! Conditional recurrence and regional ranking checks over RTL transitions.
pub mod acceptance;
pub mod normalize;
mod progress;
mod scc;
mod target;
pub mod tasks;
pub use progress::{
    ProgressCheck, ProgressReport, Verdict, prepare, prepare_with_options, verify_progress,
};

use crate::abstraction::Graph;
use crate::initialization::InitialState;
use crate::solver::{Error, Portfolio, Result};
use crate::symbolic::transition::TransitionOptions;
use crate::verification;
use crate::vir::Design;

#[derive(Clone, Debug)]
pub struct Report {
    pub verdict: Verdict,
    pub coverage: verification::Report,
    pub components: Vec<Vec<String>>,
    /// Cyclic, structurally reachable components admitting non-goal states.
    /// These overapproximate the committed goal-avoiding suffix of the bad automaton.
    pub bad_components: Vec<Vec<String>>,
    pub checks: Vec<ProgressCheck>,
}

/// Source-aware adapter; the progress kernel independently rechecks coverage.
pub fn verify(
    design: &Design,
    graph: &Graph,
    initial_state: InitialState,
    solver: &Portfolio,
) -> Result<Report> {
    verify_with_options(
        design,
        graph,
        initial_state,
        TransitionOptions::default(),
        solver,
    )
}

pub fn verify_with_options(
    design: &Design,
    graph: &Graph,
    initial_state: InitialState,
    transition_options: TransitionOptions,
    solver: &Portfolio,
) -> Result<Report> {
    let mut system = prepare_with_options(design, graph, transition_options)?;
    let options = initial_state.options(graph.contract().assumptions.iter().map(|c| c.expression));
    let initial = system
        .initial_state(design, &options)
        .map_err(|e| Error(format!("initial-state construction: {e}")))?;
    let result = verify_progress(design, graph, &mut system, initial.predicate, solver)?;
    Ok(Report {
        verdict: result.verdict,
        coverage: verification::Report {
            input_domain: system.input_domain,
            net_semantics: system.net_semantics,
            verdict: result.coverage.verdict,
            initial_state,
            initialization: Some(initial.information),
            persistent_assumptions: result.coverage.persistent_assumptions,
            sampled_assumptions: result.coverage.sampled_assumptions,
            checks: result.coverage.checks,
        },
        components: result.components,
        bad_components: result.bad_components,
        checks: result.checks,
    })
}
