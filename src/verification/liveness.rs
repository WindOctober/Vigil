//! Exclude recurrent counterexamples to the checked environment -> target contract.
//! Each CNF clause is universal; all the literals of its negation refer to ONE run.
use super::{
    Verdict,
    probes::{self, ExprProbes, LIMIT},
    rank::RankOrder,
    reachability, scc,
};
use crate::{
    abstraction::Graph,
    frontend::LoweredModel,
    initialization::InitialState,
    logic::{
        cancellation::CancellationEvent, ltl::Ltl, reactivity, reduction::CheckedReduction,
        source::SourceContract,
    },
    solver::{Portfolio, Query, Status},
    symbolic::{
        formula::{BoolTerm, Formula},
        transition::{
            ClockEdges, ClockSpec, RtlTransitionBase, TransitionOptions, TransitionSystem,
            event_condition,
        },
    },
};
use std::collections::{BTreeMap, BTreeSet};
mod activation;
mod observations;
mod progress;

type Event = (String, BoolTerm, BTreeSet<String>);

struct CertificateProbes {
    ranks: BTreeMap<String, ExprProbes>,
    activations: BTreeMap<crate::vir::ExprId, activation::Probes>,
}

#[derive(Clone)]
pub(super) struct CompiledBranch {
    pub label: String,
    pub fg_step: BoolTerm,
    pub has_fg: bool,
    pub gf: Vec<Event>,
}
#[derive(Clone)]
pub(super) struct CompiledStreett {
    pub name: String,
    pub branches: Vec<CompiledBranch>,
}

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

pub(super) fn cancellations(
    source: &SourceContract,
) -> impl Iterator<Item = &crate::logic::cancellation::Cancellation> {
    source.cancellations.iter().chain(
        source
            .cross_clock_domains
            .iter()
            .flat_map(|d| &d.cancellations),
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_with_premises(
    model: &LoweredModel,
    initial: InitialState,
    clocks: &[ClockSpec],
    options: TransitionOptions,
    checked: &CheckedReduction,
    source: SourceContract,
    rtl_base: Option<&RtlTransitionBase>,
    host_solver: &Portfolio,
) -> Result<Report, String> {
    let design = &model.design.design;
    let graph = &model.graph;
    let solver = &host_solver.short(graph.smt_timeout);
    let route = graph.route.as_ref();
    if source.contract.target != checked.original().target
        || source.contract.clock_assumptions != checked.original().clock_assumptions
        || source.contract.assumptions != checked.original().assumptions
    {
        return Err("checked logical contract does not match the fixed RTL contract".into());
    }
    let mut requested = graph.state_expressions();
    requested.extend(initial.expressions());
    requested.extend(source.atoms.values());
    requested.extend(source.local_guards.values().map(|&(_, rhs)| rhs));
    requested.extend(cancellations(&source).map(|c| c.condition));
    requested.extend(
        source
            .cross_clock_domains
            .iter()
            .flat_map(|d| d.atoms.values()),
    );
    if route.is_none() {
        requested.extend(
            graph
                .ranks()
                .iter()
                .flat_map(|r| r.components().map(|(_, id)| id)),
        );
        requested.extend(graph.ranks().iter().filter_map(|r| r.activation));
    }
    let activations: BTreeMap<_, _> = graph
        .ranks()
        .iter()
        .filter_map(|r| r.activation)
        .filter(|_| route.is_none())
        .map(|id| (id, activation::Probes::select(design, id)))
        .collect();
    let ranks = graph
        .ranks()
        .iter()
        .filter(|_| route.is_none())
        .map(|r| {
            let roots: Vec<_> = r
                .components()
                .map(|(_, id)| id)
                .chain(r.activation)
                .chain(r.region.iter().map(|n| graph.nodes()[n.0].predicate))
                .collect();
            (r.name.clone(), ExprProbes::select(design, &roots, LIMIT))
        })
        .collect();
    let probes = CertificateProbes { ranks, activations };
    let lemma_probes: Vec<_> = graph
        .lemmas
        .iter()
        .filter(|_| route.is_none())
        .map(|l| {
            let roots: Vec<_> = std::iter::once(l.predicate)
                .chain(l.dependencies.iter().map(|&i| graph.lemmas[i].predicate))
                .collect();
            ExprProbes::select(design, &roots, LIMIT)
        })
        .collect();
    let checkpoint_probes = route.map_or_else(Vec::new, |r| {
        super::lasso::checkpoint_probes(design, graph, r)
    });
    let probe_ids: BTreeSet<_> = probes
        .activations
        .values()
        .flat_map(activation::Probes::ids)
        .chain(
            probes
                .ranks
                .values()
                .chain(&lemma_probes)
                .chain(checkpoint_probes.iter().map(|p| &p.exprs))
                .flat_map(ExprProbes::ids),
        )
        .collect();
    let build = |ids: &BTreeSet<_>| {
        if let Some(base) = rtl_base {
            return base.instantiate(design, &requested, ids.iter().copied());
        }
        TransitionSystem::with_cancellations(
            design,
            &requested,
            options.clone(),
            cancellations(&source)
                .filter(|c| c.interrupted.is_some())
                .map(|c| c.condition),
            ids.iter().copied(),
            &source.rigid_locals,
            clocks,
        )
    };
    // Optional capture is unavailable in some initialization contexts ($urandom).
    // Retry without it, keeping every actual proof expression and cancellation.
    let mut sys = build(&probe_ids)
        .or_else(|e| {
            if probe_ids.is_empty() {
                Err(e)
            } else {
                build(&BTreeSet::new())
            }
        })
        .map_err(|e| e.to_string())?;
    let (signal, edge) = crate::environment::clock(design, source.timing)?;
    let scheduler = sys.clock_model.as_ref().ok_or("missing clock schedule")?;
    let component = scheduler
        .component_id(signal)
        .ok_or("target sampling clock is not scheduled")?;
    if route.is_none() && !sys.clock_progresses(signal) {
        return Err(
            "target sampling clock does not have guaranteed progress across independent time bases"
                .into(),
        );
    }
    let input = sys
        .inputs
        .iter()
        .find(|i| i.signal == signal)
        .ok_or("missing sampling input")?;
    let sample = event_condition(&mut sys.formula, &input.before, &input.sampled, edge)
        .map_err(|e| e.to_string())?;
    let mut domain_samples = Vec::new();
    for d in &source.cross_clock_domains {
        let (sig, edge) = crate::environment::clock(design, d.timing)?;
        scheduler
            .component_id(sig)
            .ok_or("cross-clock premise clock is not scheduled")?;
        if !sys.clock_progresses(sig) {
            return Err(format!(
                "cross-clock premise clock {} does not have guaranteed progress across independent time bases",
                d.clock
            ));
        }
        let input = sys
            .inputs
            .iter()
            .find(|i| i.signal == sig)
            .ok_or("missing sampling input")?;
        domain_samples.push(
            event_condition(&mut sys.formula, &input.before, &input.sampled, edge)
                .map_err(|e| e.to_string())?,
        );
    }
    // In a finite cyclic waveform, infinitely many advances are equivalent to
    // infinitely many rising edges. One representative suffices per interval component.
    let mut clock_justice = Vec::new();
    for c in scheduler.progress_representatives() {
        if c.signal != component {
            let posedge = c.edge_event(&mut sys.formula, ClockEdges::Posedge);
            clock_justice.push((
                format!("clock:{}:posedge", c.config.signal),
                posedge,
                BTreeSet::new(),
            ));
        }
    }
    let initial = sys
        .initial_state(
            design,
            &initial.options(graph.contract().assumptions.iter().map(|c| c.expression)),
        )
        .map_err(|e| e.to_string())?
        .predicate;
    let (domain, schedule) = sys.clock_constraints();
    // Use the same admissible RTL steps for lemmas, ranks, and witnesses as for
    // standalone coverage. Temporal fairness stays in the acceptance condition.
    let environment = crate::environment::constrain_scheduled_step(
        design,
        graph.contract(),
        &mut sys,
        schedule.clone(),
    )?;
    let mut events = BTreeMap::new();
    for c in cancellations(&source) {
        events.insert(
            c.condition,
            CancellationEvent::at_step(&mut sys, c.condition),
        );
    }
    let local_types: BTreeMap<_, _> = source
        .rigid_locals
        .iter()
        .map(|&id| (id, design.variable(id).ty.clone()))
        .collect();
    let f = &mut sys.formula;
    let ap = source.observe_step(
        f,
        sample.clone(),
        &sys.pre_expressions,
        &events,
        &sys.assertion_starts,
        &sys.rigid_locals,
        &local_types,
    )?;
    let observed = graph
        .observations()
        .iter()
        .filter(|o| o.kind == "history")
        .map(|o| o.target.as_str())
        .collect();
    let cells = checked
        .observed_cells(&observed)
        .enumerate()
        .map(|(i, name)| (name.to_owned(), slots(f, "history", i)))
        .collect();
    let ext = checked.extend(f, &ap.atoms, sample.clone(), &cells)?;
    let mut initial = f.and(initial, ap.initial.clone());
    initial = f.and(initial, ext.initial.clone());
    let mut step = f.and(environment, ap.relation.clone());
    step = f.and(step, ext.relation.clone());
    let mut histories = observations::ProofHistories {
        reduction: cells,
        cancellations: ap.histories,
        atoms: ap.atoms,
    };
    let mut cancel_cells = ap.cells;
    let mut cross_acceptance = Vec::new();
    for (idx, ((d, reduction), sample)) in source
        .cross_clock_domains
        .iter()
        .zip(checked.clock_assumptions())
        .zip(domain_samples)
        .enumerate()
    {
        let obs = d.observe_step(
            f,
            sample.clone(),
            &sys.pre_expressions,
            &events,
            &sys.assertion_starts,
        )?;
        let family = format!("history_clk_{idx}");
        let bindings = reduction
            .observed_cells(&observed)
            .enumerate()
            .map(|(i, n)| (n.to_owned(), slots(f, &family, i)))
            .collect();
        let extension = reduction.extend(f, &obs.atoms, sample.clone(), &bindings)?;
        for term in [obs.initial, extension.initial.clone()] {
            initial = f.and(initial, term);
        }
        for term in [obs.relation, extension.relation.clone()] {
            step = f.and(step, term);
        }
        let (units, streett, vacuous) = reactivity::plan_assumptions(reduction.assumptions())?;
        let compiled = compile_acceptance(
            f,
            &sample,
            &format!("[{}] ", d.clock),
            &units.fg,
            &units.gf,
            &streett,
            |p, f| reduction.predicate(p, f, &obs.atoms, &extension),
        )?;
        cross_acceptance.push((compiled, vacuous));
        histories.reduction.extend(bindings);
        histories.cancellations.extend(obs.histories);
        histories.atoms.extend(obs.atoms);
        cancel_cells.extend(obs.cells);
    }
    histories.bind(model, &source, &mut sys, &sample, &mut initial, &mut step)?;
    let mut report = Report {
        property_proved: false,
        property_refuted: false,
        coverage: "NotRequiredForWitness".into(),
        obligations: vec![],
    };
    let mut reach = None;
    let certified = if route.is_none() {
        let coverage = super::coverage::verify_coverage_with_lemma_probes(
            design,
            graph,
            &mut sys,
            initial.clone(),
            domain.clone(),
            step.clone(),
            solver,
            Some(&lemma_probes),
        )
        .map_err(|e| e.to_string())?;
        report.coverage = format!("{:?}", coverage.verdict);
        // The coverage API only returns a certified frame after full lemma replay.
        // Snapshot the global product here, before any FG or graph restriction.
        if coverage.certified.is_some()
            && (coverage.verdict == Verdict::CoverageFailed
                || (coverage.verdict == Verdict::Proven && !graph.ranks().is_empty()))
        {
            let all;
            let diagnostic_ids = if graph.goal_lemmas.is_empty() {
                all = (0..graph.lemmas.len()).collect::<Vec<_>>();
                &all
            } else {
                &graph.goal_lemmas
            };
            reach = Some(reachability::Context::global(
                solver,
                &mut sys,
                graph,
                &initial,
                &domain,
                &step,
                diagnostic_ids,
            ));
        }
        if coverage.verdict != Verdict::Proven {
            // An initial counterexample already occurs at startup, so only
            // successor counterexamples need 1-step or known-at-initial hints.
            let focal = coverage.checks.iter().position(|c| {
                matches!(c.obligation, super::Obligation::SuccessorCoverage(_))
                    && c.answer.status == Status::Sat
                    && !c.witness.is_empty()
            });
            for (i, c) in coverage.checks.into_iter().enumerate() {
                let mut result = serde_json::json!({"check":c.name,"outcome":c.outcome()});
                if c.obligation == super::Obligation::StateLemma {
                    result["kind"] = serde_json::json!("state_lemma");
                }
                if !c.answer.status.is_definite() {
                    if let Some(reason) = c.answer.memory_limit_reason() {
                        result["memory_limit"] = serde_json::json!(true);
                        result["reason"] = serde_json::json!(reason);
                    }
                    if c.obligation == super::Obligation::StateLemma || c.answer.memory_limited() {
                        result["attempts"] = serde_json::json!(c.answer.attempts.iter().map(|a|
                            serde_json::json!({"solver":a.backend.name(),"status":format!("{:?}",a.status),"detail":a.diagnostic})
                        ).collect::<Vec<_>>());
                    }
                }
                if let Some(path) = &c.answer.smt2 {
                    result["smt2"] = serde_json::json!(path);
                }
                if c.outcome() == "counterexample" {
                    match c.obligation {
                        super::Obligation::StateLemma => super::lemma::explain(
                            graph,
                            &mut sys,
                            solver,
                            &initial,
                            &domain,
                            &step,
                            &lemma_probes,
                            &c,
                            &mut result,
                        ),
                        super::Obligation::InitialCoverage
                        | super::Obligation::SuccessorCoverage(_) => {
                            probes::format_coverage(design, graph, &c, &mut result);
                            if Some(i) == focal
                                && let Some(ctx) = &reach
                            {
                                probes::explain_coverage(ctx, design, &sys, &c, &mut result);
                            }
                        }
                        _ => (),
                    }
                }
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
        for c in coverage
            .checks
            .iter()
            .filter(|c| c.obligation == super::Obligation::StateLemma)
        {
            report
                .obligations
                .push(serde_json::json!({"check":c.name,"outcome":c.outcome()}));
        }
        coverage.certified
    } else {
        None
    };
    let f = &mut sys.formula;
    for c in &graph.contract().assumptions {
        let a = f.is_true(sys.pre_expressions[&c.expression].clone());
        let b = f.is_true(sys.post_expressions[&c.expression].clone());
        let both = f.and(a, b);
        step = f.and(step, both);
    }
    let mut kept = vec![true; graph.edges().len()];
    if route.is_none() {
        for (i, node) in graph.nodes().iter().enumerate() {
            let Some(limit) = node.precheck_timeout else {
                continue;
            };
            let dst = crate::abstraction::NodeId(i);
            let stages = super::precheck::Control::stages(graph, dst, &mut sys, &schedule);
            let incoming: Vec<_> = graph
                .edges()
                .iter()
                .enumerate()
                .filter(|(_, e)| e.to == dst)
                .map(|(j, e)| {
                    let f = &mut sys.formula;
                    let src =
                        f.is_true(sys.pre_expressions[&graph.region_predicate(e.from)].clone());
                    let guard = f.is_true(sys.pre_expressions[&e.guard].clone());
                    (j, src, guard)
                })
                .collect();
            let mut reports = vec![vec![]; incoming.len()];
            for control in &stages {
                let live: Vec<_> = incoming
                    .iter()
                    .enumerate()
                    .filter(|(_, (j, ..))| kept[*j])
                    .collect();
                let queries = live.iter().map(|(_, (_, src, guard))| {
                    Query::new(
                        &[
                            src.clone(),
                            guard.clone(),
                            control.step.clone(),
                            control.after.clone(),
                        ],
                        &[],
                    )
                });
                for ((i, (j, ..)), (pruned, detail)) in
                    live.iter()
                        .zip(control.check_batch(host_solver, limit, queries)?)
                {
                    kept[*j] = !pruned;
                    reports[*i].push(serde_json::json!({"kind":"edge_precheck","edge":graph.edges()[*j].name,"query":detail,"pruned":pruned}));
                }
            }
            report.obligations.extend(reports.into_iter().flatten());
        }
    }
    let components = scc::filtered(graph, &vec![true; graph.nodes().len()], true, |i| kept[i]);
    let scc_names = |nodes: &[usize]| {
        nodes
            .iter()
            .map(|&n| &graph.nodes()[n].name)
            .collect::<Vec<_>>()
    };
    let focal = progress::Focal::new(reach);
    let mut complete = true;
    for obligation in reactivity::plan_joint(checked.assumptions(), checked.target())? {
        if route.is_some_and(|r| r.clause != obligation.name) {
            continue;
        }
        if obligation.vacuous || cross_acceptance.iter().any(|(_, v)| *v) {
            if route.is_some() {
                report.obligations.push(serde_json::json!({"kind":"vacuous_obligation","clause":obligation.name,"status":"Unsat"}));
                return Ok(report);
            }
            continue;
        }
        let target_atoms = obligation.target.formula.atoms();
        let f = &mut sys.formula;
        let Acceptance {
            mut suffix_step,
            mut justice,
            mut streett,
        } = compile_acceptance(
            f,
            &sample,
            "",
            &obligation.suffix,
            &obligation.justice,
            &obligation.streett,
            |p, f| checked.predicate(p, f, &histories.atoms, &ext),
        )?;
        // The first event also supplies the sample observation in a witness.
        if justice.is_empty() || route.is_some() {
            justice.insert(0, ("target_sample".into(), sample.clone(), BTreeSet::new()));
        }
        for (d, _) in &cross_acceptance {
            suffix_step = f.and(suffix_step, d.suffix_step.clone());
            justice.extend(d.justice.iter().cloned());
            streett.extend(d.streett.iter().cloned());
        }
        justice.extend(clock_justice.iter().cloned());
        if let Some(route) = route {
            let f = &mut sys.formula;
            let step = f.and(step, domain);
            let step = f.and(step, sys.relation.clone());
            let cancel_names: std::collections::HashMap<_, _> = histories
                .cancellations
                .iter()
                .map(|(name, (pre, _))| (pre, name))
                .collect();
            return super::lasso::check(
                route,
                graph,
                &mut sys,
                design,
                host_solver,
                super::lasso::Product {
                    checkpoint_probes,
                    schedule,
                    initial,
                    step,
                    suffix_step,
                    justice_names: justice.iter().map(|(name, _, _)| name.clone()).collect(),
                    justice: justice.into_iter().map(|(_, event, _)| event).collect(),
                    streett: streett
                        .into_iter()
                        .map(|s| super::lasso::StreettCycle {
                            name: s.name,
                            branches: s
                                .branches
                                .into_iter()
                                .map(|b| super::lasso::StreettBranchCycle {
                                    fg_step: b.has_fg.then_some(b.fg_step),
                                    gf: b.gf.into_iter().map(|(_, v, _)| v).collect(),
                                })
                                .collect(),
                        })
                        .collect(),
                    cells: histories
                        .reduction
                        .into_iter()
                        .map(|(name, pair)| (format!("history.{name}"), pair))
                        .chain(cancel_cells.into_iter().enumerate().map(|(i, pair)| {
                            let label = cancel_names.get(&pair.0).map_or_else(
                                || format!("cancel_history.cell#{i}"),
                                |n| format!("cancel_history.{n}"),
                            );
                            (label, pair)
                        }))
                        .collect(),
                },
            );
        }
        // On an infinite bad suffix every sample satisfies the FG restrictions;
        // non-sampling steps remain in the relation with no such restriction.
        let f = &mut sys.formula;
        let certified = certified.as_ref().ok_or("missing replayed lemma frame")?;
        let eligible = f.and(step.clone(), suffix_step);
        for region in components.iter().filter(|r| scc::cyclic(graph, r)) {
            let parts = progress::cyclic_suffixes(
                graph, certified, solver, &mut sys, region, &kept, &eligible,
            )?;
            if parts.is_empty() {
                report.obligations.push(serde_json::json!({
                    "clause": obligation.name,
                    "scc": scc_names(region),
                    "proved_by": "suffix edges excluded"
                }));
            }
            for (part, inside) in parts {
                let mut trials = vec![];
                let mut rejected = progress::Rejected::default();
                let mut checker = progress::Checker::new(
                    graph,
                    certified,
                    &kept,
                    solver,
                    &histories,
                    &sample,
                    &probes,
                    &target_atoms,
                    &focal,
                );
                let evidence = checker.exclude(
                    &mut sys,
                    &part,
                    &inside,
                    &justice,
                    &streett,
                    &mut trials,
                    &mut rejected,
                )?;
                let rejected = rejected.finish(&mut trials);
                complete &= evidence.is_some();
                let mut result = serde_json::json!({
                    "clause": obligation.name,
                    "scc": scc_names(&part),
                    "proved_by": evidence
                });
                if evidence.is_none()
                    && checker.activations.is_empty()
                    && checker.equal_rank.is_empty()
                    && trials.is_empty()
                    && rejected.is_empty()
                {
                    result["obligation"] = "missing_rank_for_scc".into();
                }
                if evidence.is_none() && !trials.is_empty() {
                    result["attempts"] = trials.into();
                }
                if !checker.equal_rank.is_empty() {
                    result["equal_rank"] = checker.equal_rank.into();
                }
                if !checker.activations.is_empty() {
                    result["activations"] = checker.activations.into();
                }
                if evidence.is_none() && !rejected.is_empty() {
                    result["local_steps_reachability_unchecked"] = serde_json::json!(rejected);
                }
                report.obligations.push(result);
            }
        }
    }
    if route.is_some() {
        return Err("unknown joint clause in lasso".into());
    }
    report.property_proved = complete;
    Ok(report)
}

struct Acceptance {
    suffix_step: BoolTerm,
    justice: Vec<Event>,
    streett: Vec<CompiledStreett>,
}

/// Lift one word's acceptance onto global steps. Off-clock steps impose no
/// suffix restriction and cannot witness a recurring event.
fn compile_acceptance(
    f: &mut Formula,
    sample: &BoolTerm,
    prefix: &str,
    suffix: &[Ltl],
    justice: &[Ltl],
    constraints: &[reactivity::StreettConstraint],
    pred: impl Fn(&Ltl, &mut Formula) -> Result<BoolTerm, String>,
) -> Result<Acceptance, String> {
    let gf = |ps: &[Ltl], f: &mut Formula| {
        ps.iter()
            .map(|p| {
                let v = pred(p, f)?;
                Ok((format!("{prefix}{p}"), f.and(sample.clone(), v), p.atoms()))
            })
            .collect::<Result<Vec<_>, String>>()
    };
    let fg_step = |ps: &[Ltl], f: &mut Formula| {
        let mut all = f.boolean(true);
        for p in ps {
            let v = pred(p, f)?;
            all = f.and(all, v);
        }
        let off = f.not(sample.clone());
        Ok::<_, String>(f.or(off, all))
    };
    let mut streett = Vec::new();
    for s in constraints {
        let name = format!("{prefix}{}", s.name);
        let mut branches = Vec::new();
        for (i, b) in s.branches.iter().enumerate() {
            branches.push(CompiledBranch {
                label: format!("{name} branch {}", i + 1),
                fg_step: fg_step(&b.fg, f)?,
                has_fg: !b.fg.is_empty(),
                gf: gf(&b.gf, f)?,
            });
        }
        streett.push(CompiledStreett { name, branches });
    }
    Ok(Acceptance {
        suffix_step: fg_step(suffix, f)?,
        justice: gf(justice, f)?,
        streett,
    })
}

fn internal_steps(
    graph: &Graph,
    sys: &mut TransitionSystem,
    region: &[usize],
    kept: &[bool],
) -> BoolTerm {
    // Factor out the concrete relation shared by abstract alternatives. In
    // particular T0's update equations stay unconditional for query slicing.
    let mut guards = BTreeMap::new();
    for edge in graph.edges().iter().zip(kept).filter_map(|(e, keep)| {
        (*keep && region.contains(&e.from.0) && region.contains(&e.to.0)).then_some(e)
    }) {
        let guard = edge_guard(graph, sys, edge);
        for t in &sys.transitions {
            if edge.transitions.contains(t.id) {
                let previous = guards
                    .entry(t.id)
                    .or_insert_with(|| sys.formula.boolean(false));
                *previous = sys.formula.or(previous.clone(), guard.clone());
            }
        }
    }
    sys.transitions
        .iter()
        .filter_map(|t| guards.remove(&t.id).map(|g| (g, &t.relation)))
        .fold(sys.formula.boolean(false), |paths, (guard, relation)| {
            let path = sys.formula.and(guard, relation.clone());
            sys.formula.or(paths, path)
        })
}

fn edge_guard(graph: &Graph, sys: &mut TransitionSystem, e: &crate::abstraction::Edge) -> BoolTerm {
    let f = &mut sys.formula;
    let src = f.is_true(sys.pre_expressions[&graph.nodes()[e.from.0].predicate].clone());
    let dst = f.is_true(sys.post_expressions[&graph.nodes()[e.to.0].predicate].clone());
    let guard = f.is_true(sys.pre_expressions[&e.guard].clone());
    let both = f.and(src, dst);
    f.and(both, guard)
}

pub(super) fn edge_step(
    graph: &Graph,
    sys: &mut TransitionSystem,
    e: &crate::abstraction::Edge,
) -> BoolTerm {
    let guarded = edge_guard(graph, sys, e);
    let f = &mut sys.formula;
    let selected = sys
        .transitions
        .iter()
        .filter(|t| e.transitions.contains(t.id))
        .fold(f.boolean(false), |a, t| f.or(a, t.relation.clone()));
    f.and(guarded, selected)
}
