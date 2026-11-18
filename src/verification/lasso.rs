//! Finite, existential witnesses for one violated joint GF/FG clause.
//! A graph edge is a restriction on a real RTL step, never a replacement for it.
use super::liveness::{Report, edge_step};
use crate::{
    abstraction::{Graph, WitnessRoute},
    solver::{ModelValue, Portfolio, Query, Status},
    symbolic::{
        formula::{BoolTerm, Formula, Node, Sort, Term, reachable},
        qualified_name,
        transition::TransitionSystem,
    },
    vir::Design,
};
use serde_json::json;

pub(super) struct Product {
    pub initial: BoolTerm,
    pub step: BoolTerm,
    pub sample: BoolTerm,
    pub suffix: BoolTerm,
    pub justice: Vec<BoolTerm>,
    pub cells: Vec<(BoolTerm, BoolTerm)>,
}

/// Alpha-rename *all* free variables together, including hidden startup choices.
/// Separate frames may share values only through explicit boundary equalities.
fn fresh(roots: &[Term]) -> Vec<Term> {
    let mut f = Formula::default();
    let map = reachable(roots)
        .into_iter()
        .filter(|t| matches!(t.node(), Node::Input(_)))
        .enumerate()
        .map(|(i, t)| {
            let name = format!("v{i}");
            let value = match t.sort() {
                Sort::Bool => f.bool_input(name).into(),
                Sort::Bits(w) => f.input(name, w),
            };
            (t.clone(), value)
        })
        .collect();
    f.substitute(roots, &map)
}

pub(super) fn check(
    route: &WitnessRoute,
    graph: &Graph,
    sys: &mut TransitionSystem,
    design: &Design,
    solver: &Portfolio,
    product: Product,
) -> Result<Report, String> {
    let edges: Vec<_> = route.edges.iter().map(|&i| &graph.edges()[i]).collect();
    let loop_start = route.loop_start;
    let paths: Vec<_> = edges.iter().map(|e| edge_step(graph, sys, e)).collect();
    let mut boundary: Vec<(Term, Term)> = Vec::new();
    let mut names = Vec::new();
    for (id, a, b) in sys
        .updates
        .iter()
        .map(|u| (u.signal, &u.before, &u.after))
        .chain(sys.inputs.iter().map(|i| (i.signal, &i.before, &i.sampled)))
    {
        let sig = design.signal(id);
        names.push(qualified_name(design, sig.scope, &sig.name));
        boundary.extend([(a.payload(), b.payload()), (a.special(), b.special())]);
    }
    for h in &sys.histories {
        boundary.extend([
            (h.before.payload(), h.after.payload()),
            (h.before.special(), h.after.special()),
        ]);
    }
    let clocks = &sys
        .clock_model
        .as_ref()
        .ok_or("missing clock schedule")?
        .clocks;
    for c in clocks {
        boundary.push((c.current.clone(), c.next.clone()));
    }
    boundary.extend(product.cells.into_iter().map(|(a, b)| (a.into(), b.into())));

    let f = &mut sys.formula;
    let not_sample = f.not(product.sample.clone());
    let suffix = f.or(not_sample, product.suffix);
    // Infinite sampling is required even when the violated clause has no GF literal.
    let mut events = vec![product.sample.clone()];
    events.extend(
        product
            .justice
            .into_iter()
            .map(|v| f.and(product.sample.clone(), v)),
    );
    events.extend(
        clocks
            .iter()
            .filter(|c| c.config.progress)
            .map(|c| c.advance.clone()),
    );
    let prefix = &paths[..loop_start];
    let cycle = &paths[loop_start..];
    let bad_round = Round {
        edges: cycle,
        relation: f.and(product.step.clone(), suffix),
        boundary: &boundary,
        events: &events,
    };
    let region = route.recurrent.map(|id| {
        let node = &graph.nodes()[id.0];
        let pred = f.is_true(sys.pre_expressions[&node.predicate].clone());
        let head = f.is_true(
            sys.pre_expressions[&graph.nodes()[edges[loop_start].from.0].predicate].clone(),
        );
        (f.and(pred, head), node.name.as_str())
    });
    let mut walk = Walk::new(f);
    let mut start = product.initial;
    for path in prefix {
        let allowed = f.and(product.step.clone(), path.clone());
        let allowed = f.and(allowed, start);
        walk.push(f, allowed, &boundary, &events, names.len());
        start = f.boolean(true);
    }
    if let Some((region, name)) = region {
        // R is a predicate on the *whole product boundary*. Project a legal
        // pre-frame so derived expressions and bound history observations have
        // precisely the same interpretation at entry and return.
        let member = f.and(product.step.clone(), region.clone());
        let mut entry = Walk::new(f);
        entry.push(f, member.clone(), &boundary, &[], 0);
        let admitted = entry.constraints;
        let shared = entry.first;
        let admission = f.and(member.clone(), start);
        walk.push(f, admission, &boundary, &[], 0);
        let reachable = solver
            .check(&Query::new(&[walk.constraints], &[]).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?
            .status;
        let mut checks = vec![json!({"kind":"region_entry","status":format!("{reachable:?}")})];
        let mut closed = false;
        if reachable == Status::Sat {
            let mut round = Walk::new(f);
            round.cycle(f, &bad_round, region, 0);
            // Use another independent membership frame; neither its choices nor
            // choices in the reachable prefix may constrain all future rounds.
            round.push(f, member, &boundary, &[], 0);
            // Only actual boundary *values* are shared. Their terms may be
            // composite (e.g. constant four-state rails), not plain variables.
            let mut anchor_formula = Formula::default();
            let anchors: Vec<_> = shared
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    let name = format!("entry_{i}");
                    match t.sort() {
                        Sort::Bool => anchor_formula.bool_input(name).into(),
                        Sort::Bits(w) => anchor_formula.input(name, w),
                    }
                })
                .collect();
            let entry = link(f, admitted, &anchors, &shared);
            let extension = link(f, round.constraints, &anchors, &round.first);
            let failed = f.not(extension);
            let query =
                Query::missing_extension(&entry, &failed, &anchors).map_err(|e| e.to_string())?;
            let result = solver.check(&query).map_err(|e| e.to_string())?.status;
            closed = result == Status::Unsat;
            checks.push(json!({"kind":"region_without_bad_round","status":format!("{result:?}")}));
        }
        return Ok(Report {
            property_proved: false,
            property_refuted: closed,
            coverage: "NotRequiredForWitness".into(),
            obligations: vec![json!({"kind":"recurrent_region","clause":route.clause,
                "invariant":name,"checks":checks})],
        });
    }
    let entry = walk.cycle(f, &bad_round, start, names.len());
    let closed = link(f, walk.constraints, &walk.last, &entry);
    let query = Query::new(&[closed], &walk.observations).map_err(|e| e.to_string())?;
    let answer = solver.check(&query).map_err(|e| e.to_string())?;
    let mut frames = Vec::new();
    if answer.status == Status::Sat {
        for (edge, row) in edges
            .iter()
            .zip(answer.model.chunks_exact(1 + 2 * names.len()))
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
        obligations: vec![json!({
            "kind":"concrete_lasso","clause":route.clause,"loop_start":loop_start,
            "status":format!("{:?}",answer.status),"frames":frames,
        })],
    })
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
    first: Vec<Term>,
    last: Vec<Term>,
    observations: Vec<Term>,
}

/// Identical bad-suffix and acceptance semantics for both witness modes.
struct Round<'a> {
    edges: &'a [BoolTerm],
    relation: BoolTerm,
    boundary: &'a [(Term, Term)],
    events: &'a [BoolTerm],
}

impl Walk {
    fn new(f: &mut Formula) -> Self {
        Self {
            constraints: f.boolean(true),
            first: vec![],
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
    ) -> (Vec<Term>, Vec<Term>) {
        let mut roots = vec![allowed.into()];
        roots.extend(boundary.iter().map(|(a, _)| a.clone()));
        roots.extend(boundary.iter().map(|(_, b)| b.clone()));
        roots.extend(events.iter().cloned().map(Term::from));
        let frame = fresh(&roots);
        let n = boundary.len();
        let before = &frame[1..1 + n];
        let after = &frame[1 + n..1 + 2 * n];
        self.constraints = f.and(
            self.constraints.clone(),
            BoolTerm::try_from(frame[0].clone()).unwrap(),
        );
        if self.first.is_empty() {
            self.first = before.to_vec();
        } else {
            self.constraints = link(f, self.constraints.clone(), &self.last, before);
        }
        self.last = after.to_vec();
        let occurrences = &frame[1 + 2 * n..];
        if let Some(sample) = occurrences.first() {
            self.observations.push(sample.clone());
            self.observations.extend_from_slice(&before[..2 * signals]);
        }
        (before.to_vec(), occurrences.to_vec())
    }
    fn cycle(
        &mut self,
        f: &mut Formula,
        round: &Round<'_>,
        mut start: BoolTerm,
        signals: usize,
    ) -> Vec<Term> {
        let mut entry = Vec::new();
        let mut seen = vec![f.boolean(false); round.events.len()];
        for (i, path) in round.edges.iter().enumerate() {
            let allowed = f.and(round.relation.clone(), path.clone());
            let allowed = f.and(allowed, start);
            start = f.boolean(true);
            let (before, occurrences) =
                self.push(f, allowed, round.boundary, round.events, signals);
            if i == 0 {
                entry = before;
            }
            for (s, v) in seen.iter_mut().zip(occurrences) {
                *s = f.or(s.clone(), BoolTerm::try_from(v).unwrap());
            }
        }
        for s in seen {
            self.constraints = f.and(self.constraints.clone(), s);
        }
        entry
    }
}
