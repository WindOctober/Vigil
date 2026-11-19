//! Exclude recurrent counterexamples to the checked environment -> target contract.
//! Each CNF clause is universal; all the literals of its negation refer to ONE run.
use super::{Verdict, rank::RankOrder, scc};
use crate::{
    abstraction::Graph,
    frontend::LoweredModel,
    initialization::InitialState,
    logic::{
        cancellation::CancellationEvent,
        ltl::{Binary, Ltl, Unary},
        reactivity,
        reduction::CheckedReduction,
        source::SourceContract,
    },
    solver::{Portfolio, Query, Status},
    symbolic::{
        formula::{BoolTerm, Formula},
        transition::{ClockSpec, TransitionOptions, TransitionSystem, event_condition},
    },
    vir::{Design, ExprId, ExprKind},
};
use std::collections::BTreeMap;
mod observations;

#[derive(serde::Serialize)]
pub struct Report {
    pub property_proved: bool,
    pub property_refuted: bool,
    pub coverage: String,
    pub obligations: Vec<serde_json::Value>,
}

fn slots(f: &mut Formula, family: &str, i: usize) -> (BoolTerm, BoolTerm) {
    (
        f.bool_input(format!("vigil_logic_{family}_{i}_pre")),
        f.bool_input(format!("vigil_logic_{family}_{i}_post")),
    )
}

// External inputs change atomically in the settled-input model. Evaluate the
// whole predicate at each boundary; do not infer events on internal RTL signals.
fn input_condition(d: &Design, sys: &TransitionSystem, id: ExprId) -> bool {
    match d.expression(id).kind {
        ExprKind::Signal(s) => d
            .resolve_input_alias(s)
            .is_some_and(|s| sys.inputs.iter().any(|i| i.signal == s)),
        ExprKind::Constant(_) => true,
        ExprKind::Unary { operand, .. } | ExprKind::Cast { value: operand, .. } => {
            input_condition(d, sys, operand)
        }
        ExprKind::Binary { left, right, .. } => {
            input_condition(d, sys, left) && input_condition(d, sys, right)
        }
        _ => false,
    }
}

pub(super) fn verify(
    model: &LoweredModel,
    initial: InitialState,
    clocks: &[ClockSpec],
    options: TransitionOptions,
    checked: &CheckedReduction,
    solver: &Portfolio,
) -> Result<Report, String> {
    let design = &model.design.design;
    let graph = &model.graph;
    let route = graph.route.as_ref();
    let source = SourceContract::read(design, graph.contract().target.ok_or("no fixed target")?)?;
    if source.contract.target != checked.original().target
        || source.contract.assumptions != checked.original().assumptions
    {
        return Err("checked logical contract does not match the fixed RTL contract".into());
    }
    let mut requested = graph.state_expressions();
    requested.extend(initial.expressions());
    requested.extend(source.atoms.values());
    requested.extend(source.cancellations.iter().map(|c| c.condition));
    requested.extend(graph.ranks().iter().map(|r| r.expression));
    let mut sys =
        TransitionSystem::with_options(design, &requested, options).map_err(|e| e.to_string())?;
    sys.schedule_clocks(design, clocks)
        .map_err(|e| e.to_string())?;
    let (signal, edge) = crate::environment::clock(design, source.timing)?;
    let scheduler = sys.clock_model.as_ref().ok_or("missing clock schedule")?;
    let clock = scheduler
        .clock(signal)
        .ok_or("target sampling clock is not scheduled")?;
    if route.is_none() && scheduler.clocks.iter().any(|c| c.advance != clock.advance) {
        return Err(
            "infinite target sampling is not guaranteed across independent time bases".into(),
        );
    }
    let input = sys
        .inputs
        .iter()
        .find(|i| i.signal == signal)
        .ok_or("missing sampling input")?;
    let sample = event_condition(&mut sys.formula, input, edge).map_err(|e| e.to_string())?;
    let initial = sys
        .initial_state(
            design,
            &initial.options(graph.contract().assumptions.iter().map(|c| c.expression)),
        )
        .map_err(|e| e.to_string())?
        .predicate;
    let (domain, schedule) = sys.clock_constraints();
    if source
        .cancellations
        .iter()
        .any(|c| !input_condition(design, &sys, c.condition))
    {
        return Err("unresolved intra-step cancellation: expected an input-only predicate of constants, casts, unary or binary operators".into());
    }
    let f = &mut sys.formula;
    let values = source
        .atoms
        .values()
        .map(|id| (*id, f.is_true(sys.pre_expressions[id].clone())))
        .collect();
    let mut events = BTreeMap::new();
    for c in &source.cancellations {
        let disabled = f.is_true(sys.post_expressions[&c.condition].clone());
        events.insert(
            c.condition,
            CancellationEvent {
                occurred: disabled.clone(),
                disabled,
            },
        );
    }
    let ap = source.observe(f, sample.clone(), &values, &events)?;
    let cells = checked
        .histories()
        .enumerate()
        .map(|(i, (name, ..))| (name.to_owned(), slots(f, "history", i)))
        .collect();
    let ext = checked.extend(f, &ap.atoms, sample.clone(), &cells)?;
    let mut initial = f.and(initial, ap.initial.clone());
    initial = f.and(initial, ext.initial.clone());
    let mut step = f.and(schedule, ap.relation.clone());
    step = f.and(step, ext.relation.clone());
    let histories = observations::ProofHistories {
        reduction: &cells,
        source: &ap,
    };
    histories.bind(model, &source, &mut sys, &mut initial, &mut step)?;
    let mut report = Report {
        property_proved: false,
        property_refuted: false,
        coverage: "NotRequiredForWitness".into(),
        obligations: vec![],
    };
    if route.is_none() {
        let coverage = super::verify_coverage_in_domain(
            design,
            graph,
            &mut sys,
            initial.clone(),
            domain.clone(),
            step.clone(),
            solver,
        )
        .map_err(|e| e.to_string())?;
        report.coverage = format!("{:?}", coverage.verdict);
        if coverage.verdict != Verdict::Proven {
            for c in coverage.checks {
                let mut result = serde_json::json!({"check":c.name,"outcome":c.outcome()});
                if c.outcome() == "counterexample" && !c.proof_witness.is_empty() {
                    result["proof_observations"] = serde_json::json!(
                        c.proof_witness
                            .iter()
                            .map(
                                |v| serde_json::json!({"alias":v.name, "frame":match v.frame {
                            super::Frame::Before => "pre", super::Frame::After => "post"
                        }, "value":v.bits})
                            )
                            .collect::<Vec<_>>()
                    );
                }
                report.obligations.push(result);
            }
            return Ok(report);
        }
    }
    let f = &mut sys.formula;
    for c in &graph.contract().assumptions {
        let a = f.is_true(sys.pre_expressions[&c.expression].clone());
        let b = f.is_true(sys.post_expressions[&c.expression].clone());
        let both = f.and(a, b);
        step = f.and(step, both);
    }
    let components = scc::components(graph, &vec![true; graph.nodes().len()], true);
    let joint = checked
        .assumptions()
        .clone()
        .implies(checked.target().clone());
    let mut complete = true;
    for clause in reactivity::plan(&joint)? {
        if route.is_some_and(|r| r.clause != clause.name) {
            continue;
        }
        let mut suffix = sys.formula.boolean(true);
        let mut justice = vec![];
        let negated = clause.negated()?;
        let mut todo = vec![&negated];
        while let Some(literal) = todo.pop() {
            let f = &mut sys.formula;
            match literal {
                Ltl::Binary(Binary::And, a, b) => todo.extend([a.as_ref(), b.as_ref()]),
                Ltl::Constant(true) => (),
                Ltl::Constant(false) => suffix = f.boolean(false),
                Ltl::Unary(op, inner) => {
                    let Ltl::Unary(_, p) = inner.as_ref() else {
                        return Err("invalid planned modality".into());
                    };
                    let v = checked.predicate(p, f, &ap.atoms, &ext)?;
                    match op {
                        Unary::Eventually => suffix = f.and(suffix, v), // FG
                        Unary::Always => justice.push(v),               // GF
                        _ => return Err("invalid planned literal".into()),
                    }
                }
                _ => return Err("invalid negated clause".into()),
            }
        }
        if let Some(route) = route {
            let local = crate::environment::step_constraints(design, graph.contract(), &mut sys)?;
            let f = &mut sys.formula;
            let step = f.and(step, local);
            let step = f.and(step, domain);
            let step = f.and(step, sys.relation.clone());
            return super::lasso::check(
                route,
                graph,
                &mut sys,
                design,
                solver,
                super::lasso::Product {
                    initial,
                    step,
                    sample,
                    suffix,
                    justice,
                    cells: cells.into_values().chain(ap.cells).collect(),
                },
            );
        }
        // On an infinite bad suffix every sample satisfies the FG restrictions;
        // non-sampling steps remain in the relation with no such restriction.
        let f = &mut sys.formula;
        let no_sample = f.not(sample.clone());
        let allowed = f.or(no_sample, suffix);
        let eligible = f.and(step.clone(), allowed);
        if justice.is_empty() {
            justice.push(f.boolean(true));
        }
        for region in components.iter().filter(|r| scc::cyclic(graph, r)) {
            let internal = internal_steps(graph, &mut sys, region);
            let base = sys.formula.and(eligible.clone(), internal);
            let mut evidence = None;
            let mut trials = vec![];
            let mut rejected = vec![];
            for (j, event) in justice.iter().enumerate() {
                let trigger = sys.formula.and(sample.clone(), event.clone());
                let check = |violation: BoolTerm| -> Result<Status, String> {
                    let query =
                        Query::new(&[base.clone(), violation], &[]).map_err(|e| e.to_string())?;
                    Ok(solver.check(&query).map_err(|e| e.to_string())?.status)
                };
                let status = check(trigger.clone())?;
                if status == Status::Unsat {
                    evidence = Some(format!("event {j} excluded"));
                    break;
                }
                trials.push(format!("event {j}: {status:?}"));
                for rank in graph.ranks().iter().filter(|r| {
                    region
                        .iter()
                        .all(|n| r.region.contains(&crate::abstraction::NodeId(*n)))
                }) {
                    let f = &mut sys.formula;
                    let pre = &sys.pre_expressions[&rank.expression];
                    let post = &sys.post_expressions[&rank.expression];
                    let order = RankOrder::new(f, pre, post).map_err(|e| e.to_string())?;
                    let holds = order.holds(f, trigger.clone());
                    let (status, local) = histories.check_rank(
                        solver,
                        &[base.clone(), f.not(holds)],
                        &trigger,
                        pre,
                        post,
                    )?;
                    if let Some(local) = local {
                        rejected.push(serde_json::json!({"rank":rank.name,"event":j,"step":local}));
                    }
                    if status == Status::Unsat {
                        evidence = Some(format!("{} decreases on event {j}", rank.name));
                        break;
                    }
                    trials.push(format!("{} event {j}: {status:?}", rank.name));
                }
                if evidence.is_some() {
                    break;
                }
            }
            complete &= evidence.is_some();
            let mut result = serde_json::json!({"clause":clause.formula.to_string(),"scc":region.iter().map(|n|&graph.nodes()[*n].name).collect::<Vec<_>>(),"proved_by":evidence,"attempts":trials});
            if evidence.is_none() && !rejected.is_empty() {
                result["local_steps_reachability_unchecked"] = serde_json::json!(rejected);
            }
            report.obligations.push(result);
        }
    }
    if route.is_some() {
        return Err("unknown joint clause in lasso".into());
    }
    report.property_proved = complete;
    Ok(report)
}

fn internal_steps(graph: &Graph, sys: &mut TransitionSystem, region: &[usize]) -> BoolTerm {
    let f = &mut sys.formula;
    let mut paths = f.boolean(false);
    for e in graph
        .edges()
        .iter()
        .filter(|e| region.contains(&e.from.0) && region.contains(&e.to.0))
    {
        let path = edge_step(graph, sys, e);
        paths = sys.formula.or(paths, path);
    }
    paths
}

pub(super) fn edge_step(
    graph: &Graph,
    sys: &mut TransitionSystem,
    e: &crate::abstraction::Edge,
) -> BoolTerm {
    let f = &mut sys.formula;
    let src = f.is_true(sys.pre_expressions[&graph.nodes()[e.from.0].predicate].clone());
    let dst = f.is_true(sys.post_expressions[&graph.nodes()[e.to.0].predicate].clone());
    let guard = f.is_true(sys.pre_expressions[&e.guard].clone());
    let both = f.and(src, dst);
    let guarded = f.and(both, guard);
    let selected = sys
        .transitions
        .iter()
        .filter(|t| e.transitions.contains(t.id))
        .fold(f.boolean(false), |a, t| f.or(a, t.relation.clone()));
    f.and(guarded, selected)
}
