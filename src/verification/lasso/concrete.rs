//! Replay concrete stimuli on the same product and port list as symbolic lassos.
mod bindings;
mod init;
use super::*;
use crate::{
    symbolic::{
        eval::{BitVal, CompiledDag, EvalValue as V, GroundArray},
        formula::Node,
        logic::Logic,
    },
    verification::concrete_trace::{Assignments, Run, Trace, literal},
    vir::VirType,
};
use bindings::{Interface, Overrides, known};
use std::{collections::BTreeMap, rc::Rc};

type Boundary = [(Term, Term)];
fn report(refuted: bool, detail: Value) -> Report {
    Report {
        property_proved: false,
        property_refuted: refuted,
        coverage: "NotRequiredForWitness".into(),
        obligations: vec![detail],
    }
}
fn brief(v: &V) -> String {
    match v {
        V::Bool(b) => b.to_string(),
        V::Bits(b) => format!("{}'h{:x}", b.width, b.n),
        V::Array(a) => format!(
            "default {:x}, {} stores: {:?}",
            a.default.n,
            a.entries.len(),
            a.entries.iter().take(4).collect::<Vec<_>>()
        ),
    }
}
struct Replay {
    dag: CompiledDag,
    pre: Vec<usize>,
    post: Vec<usize>,
    step: Vec<usize>,
    suffix: Vec<usize>,
    events: Vec<usize>,
    head: usize,
    clocks: Vec<usize>,
    choices: BTreeMap<String, usize>,
}
impl Replay {
    fn new(
        io: &Interface,
        b: &Boundary,
        p: &Product,
        events: Vec<BoolTerm>,
        head: BoolTerm,
    ) -> Result<Self, String> {
        let mut roots = vec![
            p.step.clone().into(),
            p.suffix_step.clone().into(),
            head.into(),
        ];
        let mut extend = |v: Vec<Term>| {
            let start = roots.len();
            roots.extend(v);
            start..roots.len()
        };
        let pre = extend(b.iter().map(|(a, _)| a.clone()).collect());
        let post = extend(b.iter().map(|(_, z)| z.clone()).collect());
        let events = extend(events.into_iter().map(Into::into).collect());
        let clocks = extend(io.clocks.clone());
        let choices = extend(io.choices.values().cloned().collect());
        let dag = CompiledDag::new(&roots)?;
        let ids = |r: Range<usize>| dag.roots[r].to_vec();
        Ok(Self {
            step: dag.conjuncts(dag.roots[0]),
            suffix: dag.conjuncts(dag.roots[1]),
            head: dag.roots[2],
            pre: ids(pre),
            post: ids(post),
            events: ids(events),
            clocks: ids(clocks),
            choices: io.choices.keys().cloned().zip(ids(choices)).collect(),
            dag,
        })
    }
    fn stimuli(
        &self,
        io: &Interface,
        b: &Boundary,
        r: &Run,
        state: &[V],
    ) -> Result<Vec<(usize, V)>, String> {
        let mut advances = vec![r.clocks.is_empty(); self.clocks.len()];
        for c in &r.clocks {
            advances[io.clock(c)?] = true;
        }
        let mut pins = self
            .clocks
            .iter()
            .copied()
            .zip(advances.into_iter().map(V::Bool))
            .collect::<Vec<_>>();
        let updates = Overrides::parse(io, b, &r.sets, false)?;
        // Sampled primary inputs become the next boundary's previous inputs.
        // Applying the same deltas again during this run is idempotent.
        for i in io.data.iter().flat_map(|&j| [j, j + 1]) {
            pins.push((self.post[i], updates.overlay(i, state[i].clone())));
        }
        for (k, id) in &self.choices {
            let Sort::Bits(w) = io.choices[k].sort() else {
                return Err("invalid schedule choice".into());
            };
            pins.push((
                *id,
                V::Bits(known(r.sets.get(k).map_or("0", String::as_str), w)?),
            ));
        }
        Ok(pins)
    }
    fn state_pins(&self, state: &[V]) -> Vec<(usize, V)> {
        self.pre
            .iter()
            .copied()
            .zip(state.iter().cloned())
            .collect()
    }
}
fn snapshot(io: &Interface, state: &[V]) -> Value {
    Value::Object(
        io.labels
            .iter()
            .zip(state)
            .filter(|(k, v)| !k.ends_with(".special") || !matches!(v,V::Bits(b) if b.n==0.into()))
            .take(16)
            .map(|(k, v)| (k.clone(), brief(v).into()))
            .collect(),
    )
}

pub(super) fn check(
    route: &WitnessRoute,
    g: &Graph,
    sys: &mut TransitionSystem,
    d: &Design,
    solver: &Portfolio,
    p: &Product,
    b: &Boundary,
) -> Result<Report, String> {
    let empty = Trace::default();
    let prefix = route.prefix_trace.as_ref().unwrap_or(&empty);
    let cycle = route.cycle_trace.as_ref().unwrap_or(&empty);
    let cycle_steps = cycle.len + route.edges.len();
    let mut io = Interface::new(d, g, sys, b, p)?;
    // State aliases used by node predicates have explicit binding equations in
    // the product. Keep their verified values for the concrete head check;
    // they are redundant and must not enlarge the symbolic round interface.
    let mut replay_boundary = b.to_vec();
    for obs in g
        .observations()
        .iter()
        .filter(|o| o.kind != "schedule_before")
    {
        let (pre, post) = &sys.observations[&obs.variable];
        replay_boundary.extend([
            (pre.payload(), post.payload()),
            (pre.special(), post.special()),
        ]);
        let name = &d.variable(obs.variable).name;
        io.labels.extend([name.clone(), format!("{name}.special")]);
        io.special.extend([false, true]);
    }
    let mut f = sys.formula.clone();
    let (mut state, init_check) = match init::state(
        &mut f,
        solver,
        &p.initial,
        &replay_boundary,
        &io,
        if cycle.init.is_empty() {
            &prefix.init
        } else {
            &cycle.init
        },
    ) {
        Ok(s) => s,
        Err(reason) => {
            return Ok(report(
                false,
                json!({"kind":"concrete_prefix_init_failed","reason":reason}),
            ));
        }
    };
    let mut head = f.boolean(true);
    if let Some(&e) = route.edges.first() {
        for n in std::iter::once(g.edges()[e].from).chain(route.recurrent) {
            let pred = f.is_true(sys.pre_expressions[&g.nodes()[n.0].predicate].clone());
            head = f.and(head, pred);
        }
    }
    let edges = route
        .edges
        .iter()
        .map(|&i| edge_step(g, sys, &g.edges()[i]))
        .collect::<Vec<_>>();
    let round = Round {
        edges: &edges,
        relation: f.and(p.step.clone(), p.suffix_step.clone()),
        boundary: b,
        events: &p.justice,
        streett: &p.streett,
    };
    let (events, universal) = if route.cycle_trace.is_some() {
        round.events()
    } else {
        Default::default()
    };
    let replay = Replay::new(&io, &replay_boundary, p, events, head.clone())?;
    let mut seen = universal.clone();
    let mut step = 0;
    let mut entry = vec![];
    for (suffix, trace) in [(false, prefix), (true, cycle)] {
        if suffix && trace.len != 0 {
            entry = state.clone();
        }
        let mut clauses = replay.step.clone();
        if suffix {
            clauses.extend(&replay.suffix);
        }
        for run in &trace.runs {
            let failure = |reason: String, step, state: &[V]| {
                report(
                    false,
                    json!({
                        "kind": if suffix {"concrete_cycle_step_failed"} else {"concrete_prefix_step_failed"},
                        "step":step, "reason":reason, "signals":snapshot(&io,state),
                        "assignments":run.sets, "clocks":run.clocks
                    }),
                )
            };
            let fixed = match replay.stimuli(&io, b, run, &state) {
                Ok(p) => p,
                Err(reason) => return Ok(failure(reason, step, &state)),
            };
            for _ in 0..run.repeat {
                let mut pins = replay.state_pins(&state);
                pins.extend_from_slice(&fixed);
                let result = replay.dag.run(&pins, &clauses, &[]).and_then(|v| {
                    if suffix {
                        for ((acc, &all), &i) in seen.iter_mut().zip(&universal).zip(&replay.events)
                        {
                            let Some(V::Bool(event)) = v[i] else {
                                return Err(format!(
                                    "unresolved event: {}",
                                    replay.dag.describe(i)
                                ));
                            };
                            *acc = if all { *acc && event } else { *acc || event };
                        }
                    }
                    replay
                        .post
                        .iter()
                        .enumerate()
                        .map(|(j, &i)| {
                            v[i].clone()
                                .ok_or_else(|| format!("unresolved post-state: {}", io.labels[j]))
                        })
                        .collect()
                });
                match result {
                    Ok(next) => state = next,
                    Err(reason) => return Ok(failure(reason, step, &state)),
                }
                step += 1;
            }
        }
    }
    let success = |kind: &str, status: Status| {
        report(
            status == Status::Sat,
            json!({"kind":kind,"clause":route.clause,"status":format!("{status:?}"),"init_check":init_check,"prefix_steps":prefix.len,"cycle_steps":cycle_steps}),
        )
    };
    if route.cycle_trace.is_some() {
        let mut mismatches = Vec::new();
        let mut omitted = 0usize;
        for ((a, b), name) in entry.iter().zip(&state).zip(&io.labels) {
            if a != b {
                if mismatches.len() < 24 {
                    mismatches.push(json!({"signal":name,"entry":brief(a),"exit":brief(b)}));
                } else {
                    omitted += 1;
                }
            }
        }
        if !mismatches.is_empty() {
            let mut detail = json!({"kind":"concrete_cycle_not_closed","mismatches":mismatches});
            if omitted > 0 {
                detail["omitted_mismatches"] = omitted.into();
            }
            return Ok(report(false, detail));
        }
        let flags = seen.into_iter().map(|b| f.boolean(b)).collect();
        for (i, ok) in round.obligations(&mut f, flags).iter().enumerate() {
            if !matches!(ok.node(), Node::Bool(true)) {
                let name = if i < p.justice.len() {
                    &p.justice_names[i]
                } else {
                    &p.streett[i - p.justice.len()].name
                };
                return Ok(report(
                    false,
                    json!({"kind":"concrete_cycle_acceptance_failed","obligation":name}),
                ));
            }
        }
        return Ok(success("concrete_trace_lasso", Status::Sat));
    }
    if !replay
        .dag
        .run(&replay.state_pins(&state), &[], &[])
        .is_ok_and(|v| v[replay.head] == Some(V::Bool(true)))
    {
        return Ok(report(
            false,
            json!({"kind":"concrete_prefix_head_mismatch","signals":snapshot(&io,&state)}),
        ));
    }
    let ports = Ports::new(b).map_err(|e| e.to_string())?;
    let solve_pinned = |f: &mut Formula, mut path: Suffix| {
        let values = path
            .first
            .iter()
            .map(|(i, _)| state[ports.rails[*i].original].to_term(f))
            .collect();
        path.link(f, values);
        Query::new(&path.assertions, &[])
            .and_then(|q| solver.check(&q))
            .map_err(|e| e.to_string())
    };
    let mut path = Suffix::default();
    if let Some(trap) = route.recurrent {
        let member = f.and(p.step.clone(), head.clone());
        path.prefix(&mut f, &ports, std::slice::from_ref(&member), true)
            .map_err(|e| e.to_string())?;
        let mut checks = vec![];
        let mut ok = record(
            &mut checks,
            json!({"kind":"region_entry"}),
            solve_pinned(&mut f, path)?,
        ) == Status::Sat;
        if ok {
            let extension = round
                .region_extension(&mut f, &ports, &head, &member)
                .map_err(|e| e.to_string())?;
            let missing = MissingExtension::new(&mut f, &ports, extension);
            let answer = missing
                .query(&mut f, &member, &[])
                .and_then(|q| solver.check(&q))
                .map_err(|e| e.to_string())?;
            ok = record(
                &mut checks,
                json!({"kind":"region_without_bad_round"}),
                answer,
            ) == Status::Unsat;
        }
        return Ok(report(
            ok,
            json!({"kind":"recurrent_region","clause":route.clause,"invariant":g.nodes()[trap.0].name,"init_check":init_check,"prefix_steps":prefix.len,"cycle_steps":cycle_steps,"checks":checks}),
        ));
    }
    let start = f.boolean(true);
    round
        .slice_cycle(&mut f, &ports, start, &mut path, true)
        .map_err(|e| e.to_string())?;
    Ok(success(
        "concrete_prefix_lasso",
        solve_pinned(&mut f, path)?.status,
    ))
}
