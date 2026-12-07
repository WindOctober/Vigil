//! Finite, existential witnesses for one violated joint GF/FG clause.
//! A graph edge is a restriction on a real RTL step, never a replacement for it.
mod concrete;
use super::{
    liveness::{Report, edge_step},
    probes::{self, ExprProbes},
};
use crate::{
    abstraction::{Graph, WitnessRoute},
    solver::{
        self, Answer, ModelValue, Portfolio, Query, Status,
        path::{Ports, Suffix},
    },
    symbolic::{
        formula::{BoolTerm, Formula, Sort, Term},
        qualified_name,
        transition::TransitionSystem,
    },
    vir::Design,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeSet, HashSet},
    ops::Range,
    time::Duration,
};

pub(super) struct StreettCycle {
    pub name: String,
    pub branches: Vec<StreettBranchCycle>,
}
pub(super) struct StreettBranchCycle {
    pub fg_step: Option<BoolTerm>,
    pub gf: Vec<BoolTerm>,
}

pub(super) struct Product {
    pub checkpoint_probes: Vec<CheckpointProbes>,
    pub streett: Vec<StreettCycle>,
    pub schedule: BoolTerm,
    pub initial: BoolTerm,
    pub step: BoolTerm,
    pub suffix_step: BoolTerm,
    pub justice: Vec<BoolTerm>,
    pub justice_names: Vec<String>,
    pub cells: Vec<(String, (BoolTerm, BoolTerm))>,
}

pub(super) struct CheckpointProbes {
    pub exprs: ExprProbes,
    referenced: BTreeSet<String>,
}

/// One compact selection per extension obligation, in replay order. These
/// optional expression IDs prepare settled projections, never extra premises.
pub(super) fn checkpoint_probes(
    design: &Design,
    graph: &Graph,
    route: &WitnessRoute,
) -> Vec<CheckpointProbes> {
    if route.prefix_trace.is_some() || route.cycle_trace.is_some() {
        return vec![];
    }
    let cycle = route.loop_start..route.edges.len();
    let segments = route.prefix_segments.iter().skip(1).map(|range| {
        if range.end == cycle.start && route.recurrent.is_none() {
            range.start..cycle.end
        } else {
            range.clone()
        }
    });
    segments
        .chain(route.recurrent.map(|_| cycle.clone()))
        .map(|range| {
            let mut roots: Vec<_> = route.edges[range.clone()]
                .iter()
                .flat_map(|&i| {
                    let edge = &graph.edges()[i];
                    [
                        graph.nodes()[edge.from.0].predicate,
                        edge.guard,
                        graph.nodes()[edge.to.0].predicate,
                    ]
                })
                .collect();
            if range.end >= route.loop_start
                && let Some(n) = route.recurrent
            {
                roots.push(graph.nodes()[n.0].predicate);
            }
            CheckpointProbes {
                referenced: probes::references(design, &roots)
                    .0
                    .into_iter()
                    .map(|s| probes::signal_name(design, s))
                    .collect(),
                exprs: ExprProbes::select(design, &roots, probes::LIMIT),
            }
        })
        .collect()
}

pub(super) fn check(
    route: &WitnessRoute,
    graph: &Graph,
    sys: &mut TransitionSystem,
    design: &Design,
    solver: &Portfolio,
    product: Product,
) -> Result<Report, String> {
    // Different rounds need not choose the same branch. If pure GF branches
    // occur only finitely often, every later round must use the same FG-bearing
    // branch, so at most one branch may carry an FG obligation.
    // TODO: Expand witness syntax so the agent can pin at most one FG-bearing
    // branch per multi-FG Streett constraint on `vig_recurrent` routes (while
    // keeping any pure-GF branches), broadening refutation options without
    // checker-side branch enumeration or splitting proof-side obligations.
    if route.recurrent.is_some()
        && product
            .streett
            .iter()
            .any(|s| s.branches.iter().filter(|b| b.fg_step.is_some()).count() > 1)
    {
        return Err(
            "recurrent_region requires a concrete lasso or single-FG Streett assumptions".into(),
        );
    }
    let edges: Vec<_> = route.edges.iter().map(|&i| &graph.edges()[i]).collect();
    let loop_start = route.loop_start;
    if route.prefix_trace.is_none()
        && route.cycle_trace.is_none()
        && route.prefix_segments.len() < 2
        && let Some(mut detail) =
            incompatible_guards(&edges[loop_start..], sys, solver, &product.schedule)?
    {
        detail["clause"] = json!(route.clause);
        return Ok(Report {
            property_proved: false,
            property_refuted: false,
            coverage: "NotRequiredForWitness".into(),
            obligations: vec![detail],
        });
    }
    let mut boundary: Vec<(Term, Term)> = Vec::new();
    let mut names = Vec::new();
    let mut arrays = Vec::new();
    for (id, a, b) in sys
        .updates
        .iter()
        .map(|u| (u.signal, &u.before, &u.after))
        .chain(sys.inputs.iter().map(|i| (i.signal, &i.before, &i.sampled)))
    {
        // Whole arrays participate in path linking but are not scalar model observations.
        let rails = [(a.payload(), b.payload()), (a.special(), b.special())];
        if matches!(a.payload().sort(), Sort::Array { .. }) {
            arrays.extend(rails);
            continue;
        }
        let sig = design.signal(id);
        names.push(qualified_name(design, sig.scope, &sig.name));
        boundary.extend(rails);
    }
    boundary.extend(arrays);
    let mut proof_ports = Vec::new();
    for ghost in graph.ghosts() {
        let (a, b) = &sys.observations[&ghost.variable];
        let start = boundary.len();
        boundary.extend([(a.payload(), b.payload()), (a.special(), b.special())]);
        if !matches!(a.payload().sort(), Sort::Array { .. }) {
            proof_ports.push((ghost.name.clone(), start..boundary.len()));
        }
    }
    for h in &sys.histories {
        boundary.extend([
            (h.before.payload(), h.after.payload()),
            (h.before.special(), h.after.special()),
        ]);
    }
    for local in sys.rigid_locals.values() {
        boundary.extend([
            (local.payload(), local.payload()),
            (local.special(), local.special()),
        ]);
    }
    boundary.extend(
        sys.clock_model
            .as_ref()
            .ok_or("missing clock schedule")?
            .state_pairs(),
    );
    for (name, (a, b)) in &product.cells {
        let i = boundary.len();
        boundary.push((a.clone().into(), b.clone().into()));
        proof_ports.push((name.clone(), i..i + 1));
    }

    if route.prefix_trace.is_some() || route.cycle_trace.is_some() {
        return concrete::check(
            route,
            graph,
            sys,
            design,
            &solver.short(graph.smt_timeout),
            &product,
            &boundary,
        );
    }

    // Both witness encodings require the head of the cycle at precisely this
    // boundary. A negative result rejects only this finite candidate prefix.
    let head = edges[loop_start].from;
    let target = route
        .recurrent
        .filter(|r| graph.nodes()[r.0].precheck_timeout.is_some())
        .unwrap_or(head);
    let mut diagnostics = vec![];
    if route.prefix_segments.len() == 1
        && let Some(limit) = graph.nodes()[target.0].precheck_timeout
    {
        let stages = super::precheck::Control::stages(graph, target, sys, &product.schedule);
        // Relax startup and product premises too: an exclusion now applies to
        // this finite path even from an arbitrary source satisfying its first
        // real edge. The fallback retains all the original constraints.
        let edge = edge_step(graph, sys, edges[0]);
        let f = &mut sys.formula;
        let first = f.and(product.schedule.clone(), edge);
        for control in &stages {
            let mut frames = vec![first.clone()];
            frames.extend(std::iter::repeat_n(control.step.clone(), loop_start - 1));
            frames.push(f.and(product.schedule.clone(), control.before.clone()));
            let (pruned, detail) =
                control.check(solver, limit, Query::bounded_path(&frames, &boundary))?;
            diagnostics.push(
                json!({"kind":"prefix_precheck","target":graph.nodes()[target.0].name,
            "steps":loop_start,"source":"local_rtl_edge","query":detail,"pruned":pruned}),
            );
            if pruned {
                return Ok(Report {
                    property_proved: false,
                    property_refuted: false,
                    coverage: "NotRequiredForWitness".into(),
                    obligations: diagnostics,
                });
            }
        }
    }
    let paths: Vec<_> = edges.iter().map(|e| edge_step(graph, sys, e)).collect();
    let f = &mut sys.formula.clone();
    let solver = &solver.short(graph.smt_timeout);
    let events = product.justice;
    let prefix = &paths[..loop_start];
    let cycle = &paths[loop_start..];
    let ports = Ports::new(&boundary).map_err(|e| e.to_string())?;
    let bad_round = Round {
        edges: cycle,
        relation: f.and(product.step.clone(), product.suffix_step),
        boundary: &boundary,
        events: &events,
        streett: &product.streett,
    };
    let membership = |f: &mut Formula, node: crate::abstraction::NodeId| {
        f.is_true(sys.pre_expressions[&graph.nodes()[node.0].predicate].clone())
    };
    let checkpoints: Vec<_> = route
        .prefix_segments
        .iter()
        .skip(1)
        .map(|range| {
            let node = edges[range.start].from;
            let pred = membership(f, node);
            (
                f.and(product.step.clone(), pred),
                graph.nodes()[node.0].name.as_str(),
            )
        })
        .collect();
    let region = route.recurrent.map(|id| {
        let pred = membership(f, id);
        let head = membership(f, head);
        (f.and(pred, head), graph.nodes()[id.0].name.as_str())
    });
    let mut start = product.initial;
    let prefix: Vec<_> = prefix
        .iter()
        .map(|path| {
            let allowed = f.and(product.step.clone(), path.clone());
            let allowed = f.and(allowed, start.clone());
            start = f.boolean(true);
            allowed
        })
        .collect();
    if region.is_some() || !checkpoints.is_empty() {
        let mut checks = vec![];
        let region_member = region
            .as_ref()
            .map(|(r, _)| f.and(product.step.clone(), r.clone()));
        let (mut frames, first_member, kind) = match checkpoints.first() {
            Some((member, name)) => {
                let frames = prefix[route.prefix_segments[0].clone()].to_vec();
                let kind = json!({"kind":"prefix_entry","segment":0,"checkpoint":name,"steps":frames.len()});
                (frames, member, kind)
            }
            None => (
                prefix.clone(),
                region_member.as_ref().unwrap(),
                json!({"kind":"region_entry"}),
            ),
        };
        frames.push(f.and(first_member.clone(), start));
        let query = match Query::bounded_path(&frames, &boundary) {
            Ok(q) => q,
            Err(e) if !diagnostics.is_empty() => {
                diagnostics.push(
                    json!({"kind":"region_entry","status":"not_built","error":e.to_string()}),
                );
                return Ok(Report {
                    property_proved: false,
                    property_refuted: false,
                    coverage: "NotRequiredForWitness".into(),
                    obligations: diagnostics,
                });
            }
            Err(e) => return Err(e.to_string()),
        };
        let answer = solver.check(&query).map_err(|e| e.to_string())?;
        let finish = |checks, refuted| {
            let mut obligation = match &region {
                Some((_, name)) => json!({"kind":"recurrent_region","invariant":name}),
                None => json!({"kind":"checkpointed_lasso","loop_start":loop_start}),
            };
            obligation["clause"] = json!(route.clause);
            obligation["checks"] = json!(checks);
            diagnostics.push(obligation);
            Report {
                property_proved: false,
                property_refuted: refuted,
                coverage: "NotRequiredForWitness".into(),
                obligations: diagnostics,
            }
        };
        if record(&mut checks, kind, answer) != Status::Sat {
            return Ok(finish(checks, false));
        }

        let mut check_extension = |f: &mut Formula,
                                   member: &BoolTerm,
                                   extension: Suffix,
                                   kind: Value|
         -> Result<Status, String> {
            let missing = MissingExtension::new(f, &ports, extension);
            let selection = &product.checkpoint_probes[checks.len() - 1];
            let live = missing
                .live
                .iter()
                .map(|&i| ports.rails[i].original)
                .collect();
            let mut probes = StateProbes::signals(selection, sys, &names, &boundary, &live);
            probes.add_proof(sys, graph, design, &boundary, &proof_ports, &live);
            let answer = missing
                .query(f, member, &probes.terms)
                .or_else(|_| missing.query(f, member, &[]))
                .and_then(|q| solver.check(&q))
                .map_err(|e| e.to_string())?;
            let mut kind = kind;
            if answer.status == Status::Sat && !probes.terms.is_empty() {
                if let Some(state) = probes.decode(&answer.model) {
                    kind["bad_entry_state"] = state;
                }
                if let Some(state) = probes.model(
                    solver,
                    Query::bounded_path_observed(&frames, &ports, &probes.terms),
                ) {
                    checks[0]["reached_state"] = state;
                }
            }
            Ok(record(&mut checks, kind, answer))
        };
        for (i, range) in route.prefix_segments.iter().enumerate().skip(1) {
            let (member, from) = &checkpoints[i - 1];
            let steps = range.len();
            let (next, kind) = if let Some((next, to)) = checkpoints.get(i) {
                (
                    Some(next),
                    json!({"kind":"prefix_segment","segment":i,"from":from,"to":to,"steps":steps}),
                )
            } else if let Some((_, to)) = &region {
                (
                    region_member.as_ref(),
                    json!({"kind":"region_entry","segment":i,"from":from,"to":to,"steps":steps}),
                )
            } else {
                (
                    None,
                    json!({"kind":"checkpoint_lasso","segment":i,"from":from,"steps":steps,"cycle_steps":cycle.len()}),
                )
            };
            let mut extension = Suffix::default();
            if let Some(next) = next {
                extension
                    .prefix(f, &ports, std::slice::from_ref(next), true)
                    .map_err(|e| e.to_string())?;
            } else {
                let start = f.boolean(true);
                bad_round
                    .slice_cycle(f, &ports, start, &mut extension, true)
                    .map_err(|e| e.to_string())?;
            }
            extension
                .prefix(f, &ports, &prefix[range.clone()], true)
                .map_err(|e| e.to_string())?;
            if check_extension(f, member, extension, kind)? != Status::Unsat {
                return Ok(finish(checks, false));
            }
        }
        if let (Some((region, _)), Some(member)) = (&region, region_member) {
            let extension = bad_round
                .region_extension(f, &ports, region, &member)
                .map_err(|e| e.to_string())?;
            let status = check_extension(
                f,
                &member,
                extension,
                json!({"kind":"region_without_bad_round"}),
            )?;
            return Ok(finish(checks, status == Status::Unsat));
        }
        return Ok(finish(checks, true));
    }
    let (closed, query) = {
        let mut path = Suffix::default();
        let closed = bad_round
            .slice_cycle(f, &ports, start.clone(), &mut path, true)
            .map_err(|e| e.to_string())?;
        path.prefix(f, &ports, &prefix, false)
            .map_err(|e| e.to_string())?;
        let query = Query::new(&path.assertions, &[]).map_err(|e| e.to_string())?;
        (closed, query)
    };
    let answer = solver.check(&query).map_err(|e| e.to_string())?;
    drop(query);
    let mut frames = Vec::new();
    let witness = || {
        let mut walk = Walk::new(f);
        for allowed in prefix {
            walk.push(f, allowed, &boundary, &events, names.len());
        }
        let head = walk.cycle(f, &bad_round, start, names.len());
        for i in closed {
            let j = ports.rails[i].original;
            let eq = f.eq(walk.last[j].clone(), head[j].clone());
            walk.constraints = f.and(walk.constraints, eq);
        }
        let q = Query::new(&[walk.constraints], &walk.observations).ok()?;
        solver.check(&q).ok().filter(|a| a.status == Status::Sat)
    };
    if answer.status == Status::Sat
        && let Some(wit_answer) = witness()
    {
        for (edge, row) in edges
            .iter()
            .zip(wit_answer.model.chunks_exact(1 + 2 * names.len()))
        {
            let ModelValue::Bool(sample) = row[0] else {
                return Err("invalid sample observation".into());
            };
            let mut values = serde_json::Map::new();
            for (name, rails) in names.iter().zip(row[1..].chunks_exact(2)) {
                let [ModelValue::Bits(p), ModelValue::Bits(s)] = rails else {
                    return Err("invalid logic observation".into());
                };
                values.insert(name.clone(), json!(super::witness::digits(p, s)));
            }
            frames.push(json!({"edge":edge.name,"sample":sample,"signals":values}));
        }
    }
    Ok(Report {
        property_proved: false,
        property_refuted: answer.status == Status::Sat,
        coverage: "NotRequiredForWitness".into(),
        obligations: {
            let mut detail = json!({
                "kind":"concrete_lasso","clause":route.clause,"loop_start":loop_start,
                "status":format!("{:?}",answer.status),"frames":frames,
            });
            if let Some(reason) = answer.memory_limit_reason() {
                detail["memory_limit"] = json!(true);
                detail["reason"] = json!(reason);
            }
            diagnostics.push(detail);
            diagnostics
        },
    })
}

fn record(
    checks: &mut Vec<serde_json::Value>,
    mut detail: serde_json::Value,
    answer: Answer,
) -> Status {
    detail["status"] = json!(format!("{:?}", answer.status));
    detail["smt2"] = json!(answer.smt2);
    if let Some(reason) = answer.memory_limit_reason() {
        detail["memory_limit"] = json!(true);
        detail["reason"] = json!(reason);
    }
    checks.push(detail);
    answer.status
}

/// Keep the extension and anchor interface fixed. Project only the source
/// member, renaming its probes *with* that frame.
struct MissingExtension<'a> {
    ports: &'a Ports,
    live: Vec<usize>,
    anchors: Vec<Term>,
    failed: BoolTerm,
}

impl<'a> MissingExtension<'a> {
    fn anchored(f: &mut Formula, mut path: Suffix, anchors: &[Term]) -> BoolTerm {
        path.link(f, anchors.to_vec());
        path.assertions
            .into_iter()
            .fold(f.boolean(true), |a, b| f.and(a, b))
    }

    fn new(f: &mut Formula, ports: &'a Ports, extension: Suffix) -> Self {
        let live = extension.needed();
        let anchors = ports.fresh_ports(&live);
        let ext = Self::anchored(f, extension, &anchors);
        Self {
            ports,
            live,
            anchors,
            failed: f.not(ext),
        }
    }

    fn query(&self, f: &mut Formula, member: &BoolTerm, obs: &[Term]) -> solver::Result<Query> {
        let (entry, _, fresh) = self
            .ports
            .entry(member, &self.live, obs)?
            .instantiate_terms(self.ports);
        let entry = Self::anchored(f, entry, &self.anchors);
        if fresh.is_empty() {
            Query::missing_extension(&entry, &self.failed, &self.anchors)
        } else {
            Query::missing_extension_observed(&entry, &self.failed, &self.anchors, &fresh)
        }
    }
}

/// A single ordered projection, evaluated independently in the bad entry and
/// the reached checkpoint. No path locals or whole arrays escape into JSON.
#[derive(Default)]
struct StateProbes {
    fields: Vec<(&'static str, String, Range<usize>)>,
    terms: Vec<Term>,
    omitted: usize,
}

impl StateProbes {
    fn add(&mut self, group: &'static str, name: &str, terms: impl IntoIterator<Item = Term>) {
        let start = self.terms.len();
        self.terms.extend(terms);
        self.fields
            .push((group, name.to_owned(), start..self.terms.len()));
    }

    fn signals(
        selection: &CheckpointProbes,
        sys: &TransitionSystem,
        names: &[String],
        boundary: &[(Term, Term)],
        live: &HashSet<usize>,
    ) -> Self {
        // Direct live RTL first, compact expression projections second, then
        // the remaining live interface. Count each available signal just once.
        let mut candidates: Vec<_> = names
            .iter()
            .enumerate()
            .filter(|(i, _)| live.contains(&(2 * i)) || live.contains(&(2 * i + 1)))
            .map(|(i, name)| {
                let priority = if selection.referenced.contains(name) {
                    0
                } else {
                    2
                };
                (
                    priority,
                    name.as_str(),
                    [boundary[2 * i].0.clone(), boundary[2 * i + 1].0.clone()],
                )
            })
            .chain(
                selection
                    .exprs
                    .bound(sys)
                    .map(|(name, a, _)| (1, name, [a.payload(), a.special()])),
            )
            .collect();
        candidates.sort_by_key(|(priority, ..)| *priority);
        let mut seen = HashSet::new();
        let mut result = Self::default();
        for (_, name, rails) in candidates {
            if seen.insert(name) {
                if seen.len() <= 24 {
                    result.add("signals", name, rails);
                } else {
                    result.omitted += 1;
                }
            }
        }
        result
    }

    fn add_proof(
        &mut self,
        sys: &TransitionSystem,
        graph: &Graph,
        design: &Design,
        boundary: &[(Term, Term)],
        proof_ports: &[(String, Range<usize>)],
        live: &HashSet<usize>,
    ) {
        let mut aliased = HashSet::new();
        for obs in graph
            .observations()
            .iter()
            .filter(|o| o.kind != "schedule_before")
        {
            let a = &sys.observations[&obs.variable].0;
            if !matches!(a.payload().sort(), Sort::Array { .. }) {
                if matches!(obs.kind.as_str(), "history" | "cancel_history") {
                    aliased.insert(format!("{}.{}", obs.kind, obs.target));
                }
                self.add(
                    "proof_observations",
                    &design.variable(obs.variable).name,
                    [a.payload(), a.special()],
                );
            }
        }
        for (name, range) in proof_ports {
            if !aliased.contains(name) && range.clone().any(|i| live.contains(&i)) {
                self.add(
                    "proof_observations",
                    name,
                    boundary[range.clone()].iter().map(|(a, _)| a.clone()),
                );
            }
        }
    }

    fn model(&self, solver: &Portfolio, q: solver::Result<Query>) -> Option<Value> {
        let a = solver
            .short(Duration::from_secs(20))
            .recorded(&q.ok()?, "checkpoint-model-")
            .ok()?;
        if a.status != Status::Sat {
            return None;
        }
        self.decode(&a.model)
    }

    fn decode(&self, model: &[ModelValue]) -> Option<Value> {
        if model.len() != self.terms.len() {
            return None;
        }
        let mut state = json!({});
        for (group, name, range) in &self.fields {
            let bits = match &model[range.clone()] {
                [ModelValue::Bool(b)] => u8::from(*b).to_string(),
                rails => probes::read_bits(rails)?,
            };
            state[*group][name] = bits.into();
        }
        if self.omitted > 0 {
            state["omitted_signals"] = self.omitted.into();
        }
        Some(state)
    }
}

/// Necessary even across the back edge of a recurrent region: the second
/// guard reads the input boundary produced by the first global step. Forget
/// storage, region membership and fairness here; only UNSAT excludes a pair.
fn incompatible_guards(
    cycle: &[&crate::abstraction::Edge],
    sys: &mut TransitionSystem,
    solver: &Portfolio,
    schedule: &BoolTerm,
) -> Result<Option<serde_json::Value>, String> {
    use std::time::{Duration, Instant};
    let deadline = Instant::now() + Duration::from_secs(1);
    let inputs: Vec<_> = sys
        .inputs
        .iter()
        .flat_map(|i| {
            [
                (i.before.payload(), i.sampled.payload()),
                (i.before.special(), i.sampled.special()),
            ]
        })
        .chain(sys.rigid_locals.values().flat_map(|local| {
            [
                (local.payload(), local.payload()),
                (local.special(), local.special()),
            ]
        }))
        .collect();
    let mut seen = std::collections::HashSet::new();
    let f = &mut sys.formula;
    for (a, b) in cycle.iter().zip(cycle.iter().cycle().skip(1)) {
        if !seen.insert((a.guard, b.guard)) {
            continue;
        }
        let first = f.is_true(sys.pre_expressions[&a.guard].clone());
        let next = f.is_true(sys.pre_expressions[&b.guard].clone());
        if first == f.boolean(true) || next == f.boolean(true) {
            continue;
        }
        if Instant::now() >= deadline {
            break;
        }
        let first = f.and(schedule.clone(), first);
        let Ok(query) = Query::bounded_path(&[first, next], &inputs) else {
            continue;
        };
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            break;
        }
        let answer = solver
            .short(remaining)
            .recorded(&query, "cycle-pair-")
            .map_err(|e| e.to_string())?;
        if answer.status == Status::Unsat {
            return Ok(Some(
                json!({"kind":"infeasible_cycle_pair","from_edge":a.name,
                "to_edge":b.name,"query_nodes":query.node_count(),"status":"Unsat","smt2":answer.smt2}),
            ));
        }
    }
    Ok(None)
}

fn link(f: &mut Formula, mut p: BoolTerm, a: &[Term], b: &[Term]) -> BoolTerm {
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(b) {
        let eq = f.eq(x.clone(), y.clone());
        p = f.and(p, eq);
    }
    p
}

struct Walk {
    constraints: BoolTerm,
    last: Vec<Term>,
    observations: Vec<Term>,
}

/// Identical bad-suffix and acceptance semantics for both witness modes.
struct Round<'a> {
    edges: &'a [BoolTerm],
    relation: BoolTerm,
    boundary: &'a [(Term, Term)],
    events: &'a [BoolTerm],
    streett: &'a [StreettCycle],
}

impl Walk {
    fn new(f: &mut Formula) -> Self {
        Self {
            constraints: f.boolean(true),
            last: vec![],
            observations: vec![],
        }
    }
    fn push(
        &mut self,
        f: &mut Formula,
        allowed: BoolTerm,
        boundary: &[(Term, Term)],
        events: &[BoolTerm],
        signals: usize,
    ) -> (Vec<Term>, Vec<BoolTerm>) {
        let mut roots = vec![allowed.into()];
        roots.extend(boundary.iter().map(|(a, _)| a.clone()));
        roots.extend(boundary.iter().map(|(_, b)| b.clone()));
        roots.extend(events.iter().cloned().map(Term::from));
        let frame = Formula::fresh_frame(&roots);
        let n = boundary.len();
        let before = &frame[1..1 + n];
        let after = &frame[1 + n..1 + 2 * n];
        self.constraints = f.and(
            self.constraints.clone(),
            BoolTerm::try_from(frame[0].clone()).unwrap(),
        );
        if !self.last.is_empty() {
            self.constraints = link(f, self.constraints.clone(), &self.last, before);
        }
        self.last = after.to_vec();
        let occurrences = &frame[1 + 2 * n..];
        if let Some(sample) = occurrences.first() {
            self.observations.push(sample.clone());
            self.observations.extend_from_slice(&before[..2 * signals]);
        }
        (
            before.to_vec(),
            occurrences
                .iter()
                .cloned()
                .map(|t| BoolTerm::try_from(t).unwrap())
                .collect(),
        )
    }
    fn cycle(
        &mut self,
        f: &mut Formula,
        round: &Round<'_>,
        mut start: BoolTerm,
        signals: usize,
    ) -> Vec<Term> {
        let mut entry = Vec::new();
        let (events, universal) = round.events();
        let mut occurrences = Vec::new();
        for (i, path) in round.edges.iter().enumerate() {
            let allowed = f.and(round.relation.clone(), path.clone());
            let allowed = f.and(allowed, start);
            start = f.boolean(true);
            let (before, row) = self.push(f, allowed, round.boundary, &events, signals);
            if i == 0 {
                entry = before;
            }
            occurrences.push(row);
        }
        for c in round.accept(f, occurrences, &universal) {
            self.constraints = f.and(self.constraints.clone(), c);
        }
        entry
    }
}

impl Round<'_> {
    fn region_extension(
        &self,
        f: &mut Formula,
        ports: &Ports,
        region: &BoolTerm,
        member: &BoolTerm,
    ) -> solver::Result<Suffix> {
        let mut extension = Suffix::default();
        extension.prefix(f, ports, std::slice::from_ref(member), true)?;
        self.slice_cycle(f, ports, region.clone(), &mut extension, false)?;
        Ok(extension)
    }

    fn events(&self) -> (Vec<BoolTerm>, Vec<bool>) {
        // Keep unconditional events (sample first) at their original offsets.
        // One fresh frame per step shares choices between acceptance and RTL.
        let mut events = self.events.to_vec();
        let mut universal = vec![false; events.len()];
        for b in self.streett.iter().flat_map(|s| &s.branches) {
            events.extend(b.fg_step.iter().chain(&b.gf).cloned());
            universal.extend(
                b.fg_step
                    .iter()
                    .map(|_| true)
                    .chain(b.gf.iter().map(|_| false)),
            );
        }
        (events, universal)
    }

    fn accept(
        &self,
        f: &mut Formula,
        rows: Vec<Vec<BoolTerm>>,
        universal: &[bool],
    ) -> Vec<BoolTerm> {
        let mut seen: Vec<_> = universal.iter().map(|&all| f.boolean(all)).collect();
        for row in rows {
            for ((s, v), &all) in seen.iter_mut().zip(row).zip(universal) {
                *s = if all {
                    f.and(s.clone(), v)
                } else {
                    f.or(s.clone(), v)
                };
            }
        }
        self.obligations(f, seen)
    }

    /// Group reduced (all/any) event flags identically for concrete and symbolic rounds.
    fn obligations(&self, f: &mut Formula, seen: Vec<BoolTerm>) -> Vec<BoolTerm> {
        let mut constraints = Vec::new();
        let mut seen = seen.into_iter();
        for s in seen.by_ref().take(self.events.len()) {
            constraints.push(s);
        }
        for s in self.streett {
            let mut ok = f.boolean(false);
            for b in &s.branches {
                let n = usize::from(b.fg_step.is_some()) + b.gf.len();
                let branch = seen
                    .by_ref()
                    .take(n)
                    .fold(f.boolean(true), |a, v| f.and(a, v));
                ok = f.or(ok, branch);
            }
            constraints.push(ok);
        }
        constraints
    }

    /// Compute the cycle interface before alpha-renaming any step. With an
    /// open end (region check), the target membership supplies the exit uses.
    /// At a closed fixed point, one accepted round can be replayed from any
    /// full state agreeing on its head ports, not necessarily the same full state.
    fn slice_cycle(
        &self,
        f: &mut Formula,
        ports: &Ports,
        start: BoolTerm,
        path: &mut Suffix,
        close: bool,
    ) -> solver::Result<Vec<usize>> {
        assert!(!close || (path.first.is_empty() && path.assertions.is_empty()));
        let (events, universal) = self.events();
        let mut steps: Vec<_> = self
            .edges
            .iter()
            .map(|e| f.and(self.relation.clone(), e.clone()))
            .collect();
        steps[0] = f.and(steps[0].clone(), start);
        let mut closed: Vec<_> = ports.rails.iter().map(|p| close && p.aliased).collect();
        let mut cached: Vec<Option<(Vec<usize>, solver::path::Frame)>> =
            (0..steps.len()).map(|_| None).collect();
        let (mut frames, exit) = loop {
            let exit = if close {
                closed
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &b)| b.then_some(i))
                    .collect()
            } else {
                path.needed()
            };
            let mut needed = exit.clone();
            let mut next = closed.clone();
            for (slot, condition) in steps.iter().rev().enumerate() {
                let reuse = cached[slot]
                    .as_ref()
                    .is_some_and(|(prev, _)| *prev == needed);
                if !reuse {
                    let frame = ports.slice(condition, &needed, &events, true)?;
                    cached[slot] = Some((needed.clone(), frame));
                }
                let frame = &cached[slot].as_ref().unwrap().1;
                for &i in &frame.restricted {
                    next[i] = true;
                }
                needed.clone_from(&frame.incoming);
            }
            for i in needed {
                next[i] = true;
            }
            if !close || closed == next {
                let frames = cached
                    .into_iter()
                    .map(|entry| entry.unwrap().1)
                    .collect::<Vec<_>>();
                break (frames, exit);
            }
            closed = next;
        };
        let mut rows = Vec::new();
        if close {
            // Fail-closed ports also need a head value when only their post
            // survived. Pass all of K to the prefix in this case.
            frames.last_mut().unwrap().incoming.clone_from(&exit);
        }
        let mut frames = frames.into_iter();
        let tail = if close {
            let (last, after, row) = frames.next().unwrap().instantiate(ports);
            *path = last;
            rows.push(row);
            Some(after)
        } else {
            None
        };
        for frame in frames {
            rows.push(path.prepend(f, ports, frame));
        }
        path.assertions.extend(self.accept(f, rows, &universal));
        if let Some(after) = tail {
            path.link(f, after);
        }
        Ok(exit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::formula::reachable;

    #[test]
    fn closure_reaches_transitive_event_support_and_retains_restricted_posts() {
        let mut f = Formula::default();
        let (pre, post): (Vec<_>, Vec<_>) = (0..5)
            .map(|i| {
                (
                    f.bool_input(format!("pre_{i}")),
                    f.bool_input(format!("post_{i}")),
                )
            })
            .unzip();
        let mut boundary: Vec<_> = pre
            .iter()
            .zip(&post)
            .map(|(a, b)| (a.clone().into(), b.clone().into()))
            .collect();
        // Ports 0..2 are discovered over successive traversals. Port 3 is
        // only post-constrained; port 4 shares its post with an aliased port.
        let mut relation = post[3].clone();
        for i in 0..3 {
            let update = f.eq(post[i].clone(), pre[(i + 1) % 3].clone());
            relation = f.and(relation, update);
        }
        // A non-input port remains closed even if nothing reads its value.
        let constant = f.boolean(true);
        boundary.push((constant.clone().into(), post[4].clone().into()));
        let count = f.input("count".into(), 320);
        let after = f.input("count_after".into(), 320);
        let one = f.bits(320, 1);
        let tick = f.bv("bvadd", count.clone(), one);
        let update = f.eq(after.clone(), tick);
        boundary.push((count, after));
        let mem = f.array_input("mem".into(), 1, 1600);
        let new_mem = f.array_input("new_mem".into(), 1, 1600);
        let lane = f.input("lane".into(), 1600);
        let key = f.bits(1, 0);
        let write = f.store(mem.clone(), key, lane);
        let write = f.eq(new_mem.clone(), write);
        boundary.push((mem, new_mem));
        let dead = f.and(update, write);
        let round = Round {
            relation: f.and(relation, dead),
            edges: std::slice::from_ref(&constant),
            boundary: &boundary,
            events: &pre[..1],
            streett: &[],
        };
        let ports = Ports::new(&boundary).unwrap();
        let mut cycle = Suffix::default();
        let closed = round
            .slice_cycle(&mut f, &ports, constant.clone(), &mut cycle, true)
            .unwrap();
        // post[4] also survives because it is the requested aliased output.
        assert_eq!(closed, [0, 1, 2, 3, 4, 5]);
        assert_eq!(cycle.needed(), closed);
        let roots: Vec<_> = cycle.assertions.iter().cloned().map(Into::into).collect();
        let nodes = reachable(&roots);
        assert!(nodes.iter().all(|t| t.sort() == Sort::Bool));
        assert!(Query::new(&cycle.assertions, &[]).unwrap().node_count() < 32);
    }
}
