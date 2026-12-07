//! Fixed verification tasks, coverage checks, and shared proof machinery.
pub mod composition;
pub(crate) mod concrete_trace;
mod coverage;
mod lasso;
mod lemma;
pub mod liveness;
mod precheck;
mod probes;
pub mod rank;
mod reachability;
pub mod region;
pub mod scc;
pub mod step;
pub mod task;
pub(crate) mod witness;
pub use coverage::{
    Check, CoverageReport, Obligation, Verdict, verify_coverage, verify_coverage_in_domain,
};
pub use witness::{Frame, ProofValue, SignalValue};

use crate::abstraction::Graph;
use crate::initialization::InitialState;
use crate::solver::{Error, Portfolio, Result};
use crate::symbolic::formula::BoolTerm;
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
    pub deferred_temporal_assumptions: Vec<String>,
    pub checks: Vec<Check>,
}

/// Deterministic product extension. Both RHSs read the settled pre-frame;
/// the initial dependency DAG is checked by the frontend.
fn bind_ghosts(
    design: &Design,
    graph: &Graph,
    system: &mut TransitionSystem,
    sample: Option<&BoolTerm>,
    initial: &mut BoolTerm,
    step: &mut BoolTerm,
) -> std::result::Result<(), String> {
    use crate::{abstraction::GhostStep, symbolic::transition::arrays::cast_storage};
    let f = &mut system.formula;
    for g in graph.ghosts() {
        let ty = &design.variable(g.variable).ty;
        let (before, after) = system
            .observations
            .get(&g.variable)
            .ok_or("missing ghost storage")?;
        let mut value = |id| {
            cast_storage(
                f,
                system
                    .pre_expressions
                    .get(&id)
                    .ok_or("missing ghost expression")?
                    .clone(),
                ty,
            )
            .map_err(|e| e.to_string())
        };
        let init = value(g.init)?;
        let next = value(g.next)?;
        let rhs = match g.step {
            GhostStep::Global => next,
            GhostStep::Sample => f.logic_ite(
                sample
                    .ok_or("sample-clocked ghost variables require liveness verification")?
                    .clone(),
                next,
                before.clone(),
            ),
        };
        let starts = f.same_value(before.clone(), init);
        *initial = f.and(initial.clone(), starts);
        let updates = f.same_value(after.clone(), rhs);
        *step = f.and(step.clone(), updates);
    }
    Ok(())
}

/// Bind boundary aliases to scheduler state, never to an independent clock model.
fn bind_clock_observation(
    system: &mut TransitionSystem,
    obs: &crate::abstraction::Observation,
    initial: &mut BoolTerm,
    step: &mut BoolTerm,
) -> std::result::Result<bool, String> {
    if !matches!(obs.kind.as_str(), "clock_phase" | "clock_gap") {
        return Ok(false);
    }
    let clock = system
        .clock_model
        .as_ref()
        .and_then(|m| m.clocks.iter().find(|c| c.config.signal == obs.target))
        .ok_or_else(|| format!("{}: unknown configured clock '{}'", obs.kind, obs.target))?;
    let (a, b) = system
        .observations
        .get(&obs.variable)
        .ok_or("missing clock observation alias")?;
    let (current, next) = if obs.kind == "clock_gap" {
        let (gap, iv) = clock
            .gap
            .as_ref()
            .zip(clock.config.interval.as_ref())
            .ok_or_else(|| format!("clock_gap requires an interval on {}", obs.target))?;
        if a.width() != iv.gap_width() {
            return Err(format!(
                "clock_gap {} requires a {}-bit unsigned alias (max_edges={})",
                obs.target,
                iv.gap_width(),
                iv.max_edges
            ));
        }
        (&gap.current, &gap.next)
    } else {
        if a.width() != clock.width() {
            return Err("clock_phase requires a 2-bit unsigned alias".into());
        }
        (&clock.current, &clock.next)
    };
    let f = &mut system.formula;
    let known = f.logic_known(a.width(), 0, false);
    let pre = f.same_value(
        a.clone(),
        crate::symbolic::logic::Logic {
            payload: current.clone(),
            ..known.clone()
        },
    );
    let post = f.same_value(
        b.clone(),
        crate::symbolic::logic::Logic {
            payload: next.clone(),
            ..known
        },
    );
    *initial = f.and(initial.clone(), pre.clone());
    *step = f.and(step.clone(), pre);
    *step = f.and(step.clone(), post);
    Ok(true)
}

/// Bind only the source-frame alias: the key is a choice of this step,
/// not a value to initialize or carry into the next step.
fn schedule_binding(
    system: &mut TransitionSystem,
    obs: &crate::abstraction::Observation,
) -> std::result::Result<crate::symbolic::formula::BoolTerm, String> {
    let (a, b) = obs
        .target
        .split_once(':')
        .ok_or("schedule_before needs A:B")?;
    let earlier = system.schedule_before(a, b)?;
    let (pre, _) = system
        .observations
        .get(&obs.variable)
        .filter(|(pre, _)| pre.width() == 1)
        .ok_or("missing one-bit schedule_before alias")?;
    let value = system.formula.logic_from_bool(earlier);
    Ok(system.formula.same_value(pre.clone(), value))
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
    let mut system = TransitionSystem::with_clocks(design, &expressions, options, clocks)
        .map_err(|e| Error(format!("transition construction: {e}")))?;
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
        deferred_temporal_assumptions: coverage.deferred_temporal_assumptions,
        checks: coverage.checks,
    })
}
