//! Sufficient forward-simulation obligations for predicate graphs over settled RTL steps.
//! The theorem is conditional on the explicit initial boundary and environment contract.

use std::collections::BTreeMap;

use crate::abstraction::{Graph, NodeId, TransitionSelection};
use crate::solver::{Answer, Error, ModelValue, Portfolio, Query, Result, Status};
use crate::symbolic::formula::{BoolTerm, Formula};
use crate::symbolic::logic::Logic;
use crate::symbolic::transition::{TransitionId, TransitionSystem};
use crate::vir::{Design, ExprId, SignalId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Proven,
    CoverageFailed,
    InconsistentInitial,
    Inconclusive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Obligation {
    InitialFeasibility,
    InitialCoverage,
    /// Diagnostic: an empty step domain is not a failed safety obligation.
    NodeStepFeasibility(NodeId),
    SuccessorCoverage(NodeId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Frame {
    Before,
    After,
}

#[derive(Clone, Debug)]
pub struct SignalValue {
    pub signal: SignalId,
    pub name: String,
    pub frame: Frame,
    /// Exact-width, most-significant-first digits in {0, 1, x, z}.
    pub bits: String,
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
}

#[derive(Clone, Debug)]
pub struct CoverageReport {
    pub verdict: Verdict,
    pub persistent_assumptions: Vec<String>,
    pub sampled_assumptions: Vec<String>,
    pub checks: Vec<Check>,
}

impl Check {
    pub fn outcome(&self) -> &'static str {
        match (self.obligation, self.answer.status) {
            (Obligation::InitialFeasibility | Obligation::NodeStepFeasibility(_), Status::Sat) => {
                "nonempty"
            }
            (
                Obligation::InitialFeasibility | Obligation::NodeStepFeasibility(_),
                Status::Unsat,
            ) => "empty",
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

pub(crate) fn validate_transitions(graph: &Graph, system: &TransitionSystem) -> Result<()> {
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
    if !system.observations_bound {
        return Err(Error("proof observations require a trusted binding".into()));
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
            vec![initial, missing_initial],
        ),
    ];
    for (i, node) in graph.nodes().iter().enumerate() {
        let id = NodeId(i);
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
            let mut premises = vec![
                a_pre.clone(),
                a_post.clone(),
                pre[&node.predicate].clone(),
                transition.relation.clone(),
            ];
            premises.push(environment.clone());
            tasks.push((
                Obligation::NodeStepFeasibility(id),
                Some(transition.id),
                format!("{} step domain", node.name),
                premises.clone(),
            ));
            let mut escapes = premises;
            escapes.push(f.not(successors));
            tasks.push((
                Obligation::SuccessorCoverage(id),
                Some(transition.id),
                format!("{} successor coverage", node.name),
                escapes,
            ));
        }
    }
    let mut checks = Vec::new();
    for (obligation, transition, name, assertions) in tasks {
        let observe_post = matches!(obligation, Obligation::SuccessorCoverage(_));
        let observations = observations(design, system, observe_post);
        let mut terms: Vec<_> = observations
            .iter()
            .flat_map(|(_, _, _, value)| [value.payload(), value.special()])
            .collect();
        let rtl_terms = terms.len();
        terms.extend(super::observers::terms(system, observe_post));
        let query = Query::new(&assertions, &terms)?;
        let answer = solver.check(&query)?;
        let mut witness = Vec::new();
        if answer.status == Status::Sat {
            for ((signal, name, frame, _), rails) in
                observations.into_iter().zip(answer.model.chunks_exact(2))
            {
                let [ModelValue::Bits(payload), ModelValue::Bits(special)] = rails else {
                    return Err(Error("expected a two-rail bit-vector observation".into()));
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
                    name,
                    frame,
                    bits,
                });
            }
        }
        let proof_witness = if answer.status == Status::Sat {
            super::observers::decode(design, system, observe_post, &answer.model[rtl_terms..])?
        } else {
            Vec::new()
        };
        checks.push(Check {
            proof_witness,
            obligation,
            transition,
            name,
            answer,
            witness,
        });
    }
    let verdict = classify(&checks);
    Ok(CoverageReport {
        verdict,
        persistent_assumptions: contract
            .assumptions
            .iter()
            .map(|c| c.name.clone())
            .collect(),
        sampled_assumptions: contract
            .sampled
            .iter()
            .map(|a| a.condition.name.clone())
            .collect(),
        checks,
    })
}

fn truths(f: &mut Formula, expressions: &BTreeMap<ExprId, Logic>) -> BTreeMap<ExprId, BoolTerm> {
    expressions
        .iter()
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

fn observations(
    design: &Design,
    system: &TransitionSystem,
    post: bool,
) -> Vec<(SignalId, String, Frame, Logic)> {
    let mut result = Vec::new();
    for update in &system.updates {
        let name = design.signal(update.signal).name.clone();
        result.push((
            update.signal,
            name.clone(),
            Frame::Before,
            update.before.clone(),
        ));
        if post {
            result.push((update.signal, name, Frame::After, update.after.clone()));
        }
    }
    for input in &system.inputs {
        let name = design.signal(input.signal).name.clone();
        result.push((
            input.signal,
            name.clone(),
            Frame::Before,
            input.before.clone(),
        ));
        if post {
            result.push((input.signal, name, Frame::After, input.sampled.clone()));
        }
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
        && checks.iter().all(|c| c.answer.status.is_definite())
        && coverage.iter().all(|c| c.answer.status == Status::Unsat)
    {
        Verdict::Proven
    } else {
        Verdict::Inconclusive
    }
}
