//! Conditional recurrence checking for explicitly clocked `s_eventually` assertions.
//! This is a sufficient certificate checker, not a general SVA-to-Buchi compiler.
//! Local certificate failures and abstract bad SCCs are not RTL counterexamples.

use super::{scc, target};

use crate::abstraction::Graph;
use crate::solver::{Answer, Error, ModelValue, Portfolio, Query, Result, Status};
use crate::symbolic::formula::{BoolTerm, Formula};
use crate::symbolic::logic::Logic;
use crate::symbolic::transition::{TransitionOptions, TransitionSystem};
use crate::verification::{self, Frame, SignalValue};
use crate::vir::Design;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Proven,
    CoverageFailed,
    CertificateRejected,
    NeedsCertificate,
    Inconclusive,
}

#[derive(Clone, Debug)]
pub struct ProgressCheck {
    pub name: String,
    /// Classification queries describe possible bad states; other checks seek violations.
    pub classification: bool,
    pub answer: Answer,
    /// Local witness, not a reachability or infinite-execution certificate.
    pub witness: Vec<SignalValue>,
}

#[derive(Clone, Debug)]
pub struct ProgressReport {
    pub verdict: Verdict,
    pub coverage: verification::CoverageReport,
    pub components: Vec<Vec<String>>,
    /// Cyclic, structurally reachable components admitting non-goal states.
    /// These overapproximate the committed goal-avoiding suffix of the bad automaton.
    pub bad_components: Vec<Vec<String>>,
    pub checks: Vec<ProgressCheck>,
}

/// Build the symbolic frames needed by coverage and progress checks.
/// Supply the paired design and graph from one frontend lowering result.
pub fn prepare(
    design: &Design,
    graph: &Graph,
    clocks: &[crate::symbolic::transition::ClockSpec],
    options: TransitionOptions,
) -> Result<TransitionSystem> {
    prepare_with_initial(design, graph, clocks, options, &[])
}

pub(crate) fn prepare_with_initial(
    design: &Design,
    graph: &Graph,
    clocks: &[crate::symbolic::transition::ClockSpec],
    options: TransitionOptions,
    initial: &[crate::vir::ExprId],
) -> Result<TransitionSystem> {
    let target = target::extract(design, graph)?;
    let mut requested = graph.state_expressions();
    requested.extend_from_slice(initial);
    requested.push(target.goal);
    requested.extend(target.disable);
    requested.extend(graph.ranks().iter().map(|r| r.expression));
    let mut system = TransitionSystem::with_options(design, &requested, options)
        .map_err(|e| Error(format!("liveness symbolic construction: {e}")))?;
    system
        .schedule_clocks(design, clocks)
        .map_err(|e| Error(e.to_string()))?;
    require_clock(&system, &target)?;
    Ok(system)
}

fn require_clock(system: &TransitionSystem, target: &target::Target) -> Result<()> {
    system
        .clock_model
        .as_ref()
        .filter(|m| m.clock(target.clock).is_some())
        .ok_or_else(|| {
            Error(
                "the target sampling clock must be configured: no matching configured clock input"
                    .into(),
            )
        })?;
    if !target.source_progress && !system.clock_progresses(target.clock) {
        return Err(Error(
            "liveness requires explicit progress of the target clock".into(),
        ));
    }
    Ok(())
}

/// Prove conditional sampled recurrence from a trusted initial relation.
/// Use `prepare` on this paired design/graph and express `initial` over that
/// system's pre-state symbols. Coverage is checked here, not accepted as a verdict.
/// The initial relation is trusted setup, never part of the candidate certificate.
pub fn verify_progress(
    design: &Design,
    graph: &Graph,
    system: &mut TransitionSystem,
    initial: BoolTerm,
    solver: &Portfolio,
) -> Result<ProgressReport> {
    let target = target::extract(design, graph)?;
    require_clock(system, &target)?;
    let coverage = verification::verify_coverage(design, graph, system, initial, solver)?;
    let names = |component: Vec<usize>| {
        component
            .into_iter()
            .map(|id| graph.nodes()[id].name.clone())
            .collect()
    };
    let components = scc::components(graph, &vec![true; graph.nodes().len()], false)
        .into_iter()
        .map(names)
        .collect();
    let mut report = ProgressReport {
        verdict: Verdict::CoverageFailed,
        coverage,
        components,
        bad_components: vec![],
        checks: vec![],
    };
    if report.coverage.verdict != verification::Verdict::Proven {
        if report.coverage.verdict == verification::Verdict::Inconclusive {
            report.verdict = Verdict::Inconclusive;
        }
        return Ok(report);
    }
    let clock = system
        .inputs
        .iter()
        .find(|i| i.signal == target.clock)
        .cloned()
        .ok_or_else(|| Error("liveness target clock must be an external input".into()))?;
    let environment =
        crate::environment::step_constraints(design, graph.contract(), system).map_err(Error)?;
    let f = &mut system.formula;
    let goal = f.is_true(system.pre_expressions[&target.goal].clone());
    let goal_after = f.is_true(system.post_expressions[&target.goal].clone());
    let goal_execution = f.is_true(system.expressions[&target.goal].clone());
    let tick = target::event(f, &clock, target.edge).map_err(|e| Error(e.to_string()))?;
    let not_tick = f.not(tick.clone());
    let not_goal = f.not(goal.clone());
    let not_goal_after = f.not(goal_after);
    let mut domain = f.boolean(false);
    let mut node_predicates = Vec::new();
    for node in graph.nodes() {
        let predicate = f.is_true(system.pre_expressions[&node.predicate].clone());
        node_predicates.push(predicate.clone());
        domain = f.or(domain, predicate);
    }
    let mut assumptions = f.boolean(true);
    let mut assumptions_after = f.boolean(true);
    for condition in &graph.contract().assumptions {
        let before = f.is_true(system.pre_expressions[&condition.expression].clone());
        let after = f.is_true(system.post_expressions[&condition.expression].clone());
        assumptions = f.and(assumptions, before);
        assumptions_after = f.and(assumptions_after, after);
    }
    let domain = f.and(domain, assumptions);
    let step = f.and(domain.clone(), system.relation.clone());
    let step = f.and(step, assumptions_after);
    let step = f.and(step, environment);
    let mut tasks = Vec::new();
    // Sampling bridge: the goal observed at a target event agrees with the
    // pre-update execution view, and a reached goal persists until such an event.
    let equal_goal = f.eq(goal.clone(), goal_execution);
    tasks.push((
        "goal sampling alignment".into(),
        vec![step.clone(), tick.clone(), f.not(equal_goal)],
        true,
    ));
    tasks.push((
        "goal retention between target events".into(),
        vec![step.clone(), not_tick.clone(), goal, not_goal_after.clone()],
        true,
    ));
    if let Some(disable) = target.disable {
        let inactive = known_false(f, system.pre_expressions[&disable].clone());
        tasks.push((
            "disable inactive at settled boundaries".into(),
            vec![domain.clone(), f.not(inactive)],
            false,
        ));
        let inactive = known_false(f, system.expressions[&disable].clone());
        tasks.push((
            "disable inactive during step evaluation".into(),
            vec![step.clone(), f.not(inactive)],
            true,
        ));
    }
    for (name, assertions, post) in tasks {
        report.checks.push(check(
            design,
            system,
            solver,
            name,
            false,
            &assertions,
            post,
        )?);
    }
    let mut admitted = Vec::new();
    for (node, predicate) in graph.nodes().iter().zip(node_predicates) {
        let result = check(
            design,
            system,
            solver,
            format!("{} admits a non-goal state", node.name),
            true,
            &[domain.clone(), predicate, not_goal.clone()],
            false,
        )?;
        admitted.push(result.answer.status != Status::Unsat);
        report.checks.push(result);
    }
    report.bad_components = scc::components(graph, &admitted, true)
        .into_iter()
        .filter(|c| scc::cyclic(graph, c))
        .map(names)
        .collect();
    if report
        .checks
        .iter()
        .any(|c| !c.classification && c.answer.status == Status::Sat)
    {
        report.verdict = Verdict::CertificateRejected;
        return Ok(report);
    }
    if report.checks.iter().any(|c| !c.answer.status.is_definite()) {
        report.verdict = Verdict::Inconclusive;
        return Ok(report);
    }
    let mut covered_components = std::collections::HashSet::new();
    for certificate in graph.ranks() {
        let mut binding: Vec<_> = certificate
            .region
            .iter()
            .map(|id| graph.nodes()[id.0].name.clone())
            .collect();
        binding.sort();
        let component = report
            .bad_components
            .iter()
            .position(|c| {
                let mut names = c.clone();
                names.sort();
                names == binding
            })
            .ok_or_else(|| {
                Error(format!(
                    "rank {} must bind one complete reachable goal-avoiding SCC",
                    certificate.name
                ))
            })?;
        if !covered_components.insert(component) {
            return Err(Error("multiple rank certificates bind the same SCC".into()));
        }
        let before = system.pre_expressions[&certificate.expression].clone();
        let after = system.post_expressions[&certificate.expression].clone();
        let f = &mut system.formula;
        let order = crate::verification::rank::RankOrder::new(f, &before, &after)?;
        let mut region = f.boolean(false);
        let mut region_after = f.boolean(false);
        for id in &certificate.region {
            let predicate = graph.nodes()[id.0].predicate;
            let pre = f.is_true(system.pre_expressions[&predicate].clone());
            let post = f.is_true(system.post_expressions[&predicate].clone());
            region = f.or(region, pre);
            region_after = f.or(region_after, post);
        }
        let local = f.and(domain.clone(), region.clone());
        let local = f.and(local, not_goal.clone());
        let internal = f.and(step.clone(), region);
        let internal = f.and(internal, region_after);
        let internal = f.and(internal, not_goal.clone());
        let internal = f.and(internal, not_goal_after.clone());
        let known_before = order.known_before.clone();
        let known_after = order.known_after.clone();
        let strict = f.boolean(true);
        let decreases = order.holds(f, strict);
        let relaxed = f.boolean(false);
        let nonincreasing = order.holds(f, relaxed);
        // Any infinite bad abstract path eventually stays in one finite SCC.
        // Check ALL concrete internal steps, not just an agent-selected edge.
        // Exits and successful states are exempt; internal target ticks decrease
        // a finite unsigned rank, while other internal steps cannot increase it.
        let tasks = [
            (
                "rank expression is known",
                vec![local, f.not(known_before)],
                false,
            ),
            (
                "rank expression remains known",
                vec![internal.clone(), f.not(known_after)],
                true,
            ),
            (
                "rank decreases on internal target events",
                vec![internal.clone(), tick.clone(), f.not(decreases)],
                true,
            ),
            (
                "rank does not increase on other internal steps",
                vec![internal, not_tick.clone(), f.not(nonincreasing)],
                true,
            ),
        ];
        for (name, assertions, post) in tasks {
            report.checks.push(check(
                design,
                system,
                solver,
                format!("{}: {name}", certificate.name),
                false,
                &assertions,
                post,
            )?);
        }
    }
    report.verdict = if report
        .checks
        .iter()
        .any(|c| !c.classification && c.answer.status == Status::Sat)
    {
        Verdict::CertificateRejected
    } else if report.checks.iter().any(|c| !c.answer.status.is_definite()) {
        Verdict::Inconclusive
    } else if covered_components.len() != report.bad_components.len() {
        Verdict::NeedsCertificate
    } else {
        Verdict::Proven
    };
    Ok(report)
}

fn known_false(f: &mut Formula, value: Logic) -> BoolTerm {
    let known = f.is_known(value.clone());
    let truth = f.is_true(value);
    let false_value = f.not(truth);
    f.and(known, false_value)
}

fn check(
    design: &Design,
    system: &TransitionSystem,
    solver: &Portfolio,
    name: String,
    classification: bool,
    assertions: &[BoolTerm],
    post: bool,
) -> Result<ProgressCheck> {
    let mut observations = Vec::new();
    for update in &system.updates {
        observations.push((update.signal, Frame::Before, update.before.clone()));
        if post {
            observations.push((update.signal, Frame::After, update.after.clone()));
        }
    }
    for input in &system.inputs {
        observations.push((input.signal, Frame::Before, input.before.clone()));
        if post {
            observations.push((input.signal, Frame::After, input.sampled.clone()));
        }
    }
    let terms: Vec<_> = observations
        .iter()
        .flat_map(|(_, _, v)| [v.payload(), v.special()])
        .collect();
    let answer = solver.check(&Query::new(assertions, &terms)?)?;
    let mut witness = Vec::new();
    if answer.status == Status::Sat {
        for ((signal, frame, _), rails) in
            observations.into_iter().zip(answer.model.chunks_exact(2))
        {
            let [ModelValue::Bits(payload), ModelValue::Bits(special)] = rails else {
                return Err(Error("invalid rank witness rails".into()));
            };
            let bits = payload
                .bytes()
                .zip(special.bytes())
                .map(|(p, s)| match (s, p) {
                    (b'0', b'0') => '0',
                    (b'0', b'1') => '1',
                    (b'1', b'0') => 'x',
                    _ => 'z',
                })
                .collect();
            witness.push(SignalValue {
                signal,
                name: design.signal(signal).name.clone(),
                frame,
                bits,
            });
        }
    }
    Ok(ProgressCheck {
        name,
        classification,
        answer,
        witness,
    })
}
