//! Sufficient forward-simulation obligations for predicate graphs over settled RTL steps.
//! The theorem is conditional on the explicit initial boundary and environment contract.

use std::collections::BTreeMap;

use crate::abstraction::{Graph, NodeId, TransitionSelection};
use crate::solver::{Answer, Error, Portfolio, Query, Result, Status};
use crate::symbolic::formula::{BoolTerm, Formula};
use crate::symbolic::logic::Logic;
use crate::symbolic::transition::{TransitionId, TransitionSystem};
use crate::vir::{Design, ExprId};

use super::SignalValue;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Proven,
    CoverageFailed,
    LemmaFailed,
    InconsistentInitial,
    Inconclusive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Obligation {
    InitialFeasibility,
    StateLemma,
    InitialCoverage,
    SuccessorCoverage(NodeId),
}

#[derive(Clone, Debug)]
pub struct Check {
    pub obligation: Obligation,
    pub name: String,
    /// Concrete transition checked; absent for initial-state obligations.
    pub transition: Option<TransitionId>,
    pub answer: Answer,
    /// SAT witness; a coverage witness is local, not necessarily reachable.
    pub witness: Vec<SignalValue>,
    pub proof_witness: Vec<super::ProofValue>,
    pub(super) lemma_rtl_witness: Option<Vec<super::ProofValue>>,
}

#[derive(Clone, Debug)]
pub struct CoverageReport {
    /// Available only after replay in this very transition system.
    pub(super) certified: Option<super::lemma::CertifiedLemmas>,
    pub verdict: Verdict,
    pub persistent_assumptions: Vec<String>,
    pub sampled_assumptions: Vec<String>,
    /// Preserved source premises not applied by this local coverage component.
    pub deferred_temporal_assumptions: Vec<String>,
    pub checks: Vec<Check>,
}

impl Check {
    pub fn outcome(&self) -> &'static str {
        match (self.obligation, self.answer.status) {
            (Obligation::InitialFeasibility, Status::Sat) => "nonempty",
            (Obligation::InitialFeasibility, Status::Unsat) => "empty",
            (_, Status::Unsat) => "proved",
            (_, Status::Sat) => "counterexample",
            _ => "inconclusive",
        }
    }
}

/// Check coverage relative to a trusted initial relation in this transition system.
/// The design, graph, and system must come from the same lowering result; request
/// `graph.state_expressions()` when constructing the system. The caller supplies
/// `initial` over its pre-state symbols, never from an untrusted graph certificate.
/// Persistent source premises are applied at both boundaries. This establishes
/// conditional coverage, not that the supplied initial relation models RTL startup.
pub fn verify_coverage(
    design: &Design,
    graph: &Graph,
    system: &mut TransitionSystem,
    initial: BoolTerm,
    solver: &Portfolio,
) -> Result<CoverageReport> {
    let environment =
        crate::environment::step_constraints(design, graph.contract(), system).map_err(Error)?;
    let (domain, _) = system.clock_constraints();
    verify_coverage_in_domain(design, graph, system, initial, domain, environment, solver)
}

fn validate_transitions(graph: &Graph, system: &TransitionSystem) -> Result<()> {
    for edge in graph.edges() {
        if let TransitionSelection::Only(ids) = &edge.transitions {
            for id in ids {
                if !system.transitions.iter().any(|t| t.id == *id) {
                    return Err(Error(format!(
                        "abstract edge {} references unknown concrete transition {id}",
                        edge.name
                    )));
                }
            }
        }
    }
    Ok(())
}

/// Check coverage in a caller-supplied model and domain. The initial relation,
/// clock domain, environment, and observation bindings are trusted inputs:
/// this component proves coverage relative to them, not their correspondence
/// to a source property. Untrusted certificates cannot supply these predicates.
pub fn verify_coverage_in_domain(
    design: &Design,
    graph: &Graph,
    system: &mut TransitionSystem,
    initial: BoolTerm,
    clock_domain: BoolTerm,
    environment: BoolTerm,
    solver: &Portfolio,
) -> Result<CoverageReport> {
    verify_coverage_with_lemma_probes(
        design,
        graph,
        system,
        initial,
        clock_domain,
        environment,
        solver,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_coverage_with_lemma_probes(
    design: &Design,
    graph: &Graph,
    system: &mut TransitionSystem,
    mut initial: BoolTerm,
    clock_domain: BoolTerm,
    mut environment: BoolTerm,
    solver: &Portfolio,
    lemma_probes: Option<&[super::probes::ExprProbes]>,
) -> Result<CoverageReport> {
    if !system.observations_bound {
        if graph.observations().len() + graph.ghosts().len() != system.observations.len() {
            return Err(Error("missing proof observations".into()));
        }
        super::bind_ghosts(design, graph, system, None, &mut initial, &mut environment)
            .map_err(Error)?;
        for obs in graph.observations() {
            if super::bind_clock_observation(system, obs, &mut initial, &mut environment)
                .map_err(Error)?
            {
                continue;
            }
            if obs.kind != "schedule_before" {
                return Err(Error("proof observations require a trusted binding".into()));
            }
            let binding = super::schedule_binding(system, obs).map_err(Error)?;
            environment = system.formula.and(environment, binding);
        }
    }
    validate_transitions(graph, system)?;
    let f = &mut system.formula;
    let pre = truths(f, &system.pre_expressions);
    let post = truths(f, &system.post_expressions);
    let contract = graph.contract();
    let a_pre = conjunction(
        f,
        contract
            .assumptions
            .iter()
            .map(|c| pre[&c.expression].clone()),
    );
    let a_post = conjunction(
        f,
        contract
            .assumptions
            .iter()
            .map(|c| post[&c.expression].clone()),
    );
    let initial = f.and(initial, a_pre.clone());
    let initial = f.and(initial, clock_domain);
    let mut checks = Vec::new();
    let certified = super::lemma::Context {
        pre: &pre,
        post: &post,
        initial: &initial,
        environment: &environment,
        a_pre: &a_pre,
        a_post: &a_post,
    }
    .replay(design, graph, system, solver, lemma_probes, &mut checks)?;
    let mut report = CoverageReport {
        verdict: Verdict::Inconclusive,
        persistent_assumptions: contract
            .assumptions
            .iter()
            .map(|c| c.name.clone())
            .collect(),
        deferred_temporal_assumptions: contract
            .temporal
            .iter()
            .map(|id| design.property(*id).name.clone())
            .collect(),
        sampled_assumptions: contract
            .sampled
            .iter()
            .map(|a| a.condition.name.clone())
            .collect(),
        checks,
        certified: None,
    };
    let certified = match certified {
        Ok(facts) => facts,
        Err(v) => {
            report.verdict = v;
            return Ok(report);
        }
    };
    let f = &mut system.formula;
    let initial_facts = certified.pre_facts(f, &graph.initial_lemmas());
    let mut initial_cover = f.boolean(false);
    for (_, node) in graph.initial_nodes() {
        initial_cover = f.or(initial_cover, pre[&node.predicate].clone());
    }
    let missing_initial = f.not(initial_cover);
    let mut tasks = vec![
        (
            Obligation::InitialFeasibility,
            None,
            "initial domain".into(),
            vec![initial.clone()],
        ),
        (
            Obligation::InitialCoverage,
            None,
            "initial coverage".into(),
            vec![initial, initial_facts, missing_initial],
        ),
    ];
    for (i, node) in graph.nodes().iter().enumerate() {
        let id = NodeId(i);
        let facts = certified.step_facts(f, graph.node_lemmas(id));
        for transition in &system.transitions {
            let mut successors = f.boolean(false);
            for edge in graph
                .successors(id)
                .filter(|edge| edge.transitions.contains(transition.id))
            {
                let target = post[&graph.nodes()[edge.to.0].predicate].clone();
                let allowed = f.and(pre[&edge.guard].clone(), target);
                successors = f.or(successors, allowed);
            }
            // No edge guard is a premise: disabled/missing edges must not hide a step.
            let escapes = vec![
                facts.clone(),
                a_pre.clone(),
                a_post.clone(),
                pre[&node.predicate].clone(),
                transition.relation.clone(),
                environment.clone(),
                f.not(successors),
            ];
            tasks.push((
                Obligation::SuccessorCoverage(id),
                Some(transition.id),
                format!("{} successor coverage", node.name),
                escapes,
            ));
        }
    }
    let queries = tasks
        .iter()
        .map(|(_, _, _, a)| Query::new(a, &[]))
        .collect::<Result<Vec<_>>>()?;
    let answers = solver.check_batch(&queries, "proof-", |_| false)?;
    if answers[0].as_ref().unwrap().status == Status::Unsat
        && system
            .clock_model
            .as_ref()
            .is_some_and(|m| !m.locked_resets.is_empty())
    {
        return Err(Error("inconsistent initial domain with locked resets: check that startup releases every declared reset before the running boundary".into()));
    }
    let feasible = answers[0].as_ref().unwrap().status == Status::Sat;
    for ((obligation, transition, name, assertions), answer) in tasks.into_iter().zip(answers) {
        let answer = answer.expect("coverage batch runs every task");
        let result = if feasible
            && answer.status == Status::Sat
            && obligation != Obligation::InitialFeasibility
        {
            super::witness::extract_witness(
                design,
                graph,
                system,
                solver,
                &assertions,
                matches!(obligation, Obligation::SuccessorCoverage(_)),
                answer,
            )?
        } else {
            super::witness::Checked {
                answer,
                witness: vec![],
                proof_witness: vec![],
            }
        };
        report.checks.push(Check {
            proof_witness: result.proof_witness,
            lemma_rtl_witness: None,
            obligation,
            transition,
            name,
            answer: result.answer,
            witness: result.witness,
        });
    }
    report.verdict = classify(&report.checks);
    report.certified = Some(certified);
    Ok(report)
}

fn truths(f: &mut Formula, expressions: &BTreeMap<ExprId, Logic>) -> BTreeMap<ExprId, BoolTerm> {
    expressions
        .iter()
        .filter(|(_, v)| matches!(v.payload().sort(), crate::symbolic::formula::Sort::Bits(_)))
        .map(|(&id, value)| (id, f.is_true(value.clone())))
        .collect()
}

fn conjunction(f: &mut Formula, terms: impl IntoIterator<Item = BoolTerm>) -> BoolTerm {
    let mut result = f.boolean(true);
    for term in terms {
        result = f.and(result, term);
    }
    result
}

fn classify(checks: &[Check]) -> Verdict {
    let initial = checks
        .iter()
        .find(|c| c.obligation == Obligation::InitialFeasibility)
        .unwrap();
    if initial.answer.status == Status::Unsat {
        return Verdict::InconsistentInitial;
    }
    let coverage: Vec<_> = checks
        .iter()
        .filter(|c| {
            matches!(
                c.obligation,
                Obligation::InitialCoverage | Obligation::SuccessorCoverage(_)
            )
        })
        .collect();
    if coverage.iter().any(|c| c.answer.status == Status::Sat) {
        return Verdict::CoverageFailed;
    }
    if initial.answer.status == Status::Sat
        && coverage.iter().all(|c| c.answer.status == Status::Unsat)
    {
        Verdict::Proven
    } else {
        Verdict::Inconclusive
    }
}
