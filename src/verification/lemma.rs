//! Certify reachable-state facts in dependency order before narrowing a graph.
use super::{
    Frame, ProofValue,
    coverage::{Check, Obligation, Verdict},
    probes::{self, ExprProbes},
};
use crate::{
    abstraction::{Graph, StateLemma},
    solver::{Error, ModelValue, Portfolio, Query, Result, Status},
    symbolic::{
        formula::{BoolTerm, Formula, Sort},
        transition::{TransitionId, TransitionSystem},
    },
    vir::{Design, ExprId},
};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub(super) struct CertifiedLemmas {
    entries: Vec<(BoolTerm, BoolTerm)>,
}

impl CertifiedLemmas {
    pub fn pre_facts(&self, f: &mut Formula, ids: &[usize]) -> BoolTerm {
        ids.iter().fold(f.boolean(true), |facts, &i| {
            f.and(facts, self.entries[i].0.clone())
        })
    }
    pub fn step_facts(&self, f: &mut Formula, ids: &[usize]) -> BoolTerm {
        ids.iter().fold(f.boolean(true), |facts, &i| {
            let (pre, post) = &self.entries[i];
            let both = f.and(pre.clone(), post.clone());
            f.and(facts, both)
        })
    }
}

pub(super) struct Context<'a> {
    pub pre: &'a BTreeMap<ExprId, BoolTerm>,
    pub post: &'a BTreeMap<ExprId, BoolTerm>,
    pub initial: &'a BoolTerm,
    pub environment: &'a BoolTerm,
    pub a_pre: &'a BoolTerm,
    pub a_post: &'a BoolTerm,
}

impl Context<'_> {
    fn tasks(
        &self,
        graph: &Graph,
        lemma: &StateLemma,
        system: &TransitionSystem,
    ) -> Vec<(&'static str, Option<TransitionId>, Vec<BoolTerm>)> {
        let predicate = lemma.predicate;
        let deps = |frame: &BTreeMap<ExprId, BoolTerm>| -> Vec<_> {
            lemma
                .dependencies
                .iter()
                .map(|&i| frame[&graph.lemmas[i].predicate].clone())
                .collect()
        };
        let mut before = deps(self.pre);
        let mut after = deps(self.post);
        let mut f = system.formula.clone();
        before.push(f.not(self.pre[&predicate].clone()));
        after.push(f.not(self.post[&predicate].clone()));
        let mut tasks = Vec::new();
        if lemma.implication {
            tasks.push(("pre implication", None, before));
            tasks.push(("post implication", None, after));
        } else {
            before.push(self.initial.clone());
            tasks.push(("initial", None, before));
            after.extend(deps(self.pre));
            after.extend([
                self.pre[&predicate].clone(),
                self.a_pre.clone(),
                self.a_post.clone(),
                self.environment.clone(),
            ]);
            for t in &system.transitions {
                let mut step = after.clone();
                step.push(t.relation.clone());
                tasks.push(("preservation", Some(t.id), step));
            }
        }
        tasks
    }
    pub fn replay(
        &self,
        design: &Design,
        graph: &Graph,
        system: &TransitionSystem,
        solver: &Portfolio,
        plans: Option<&[ExprProbes]>,
        checks: &mut Vec<Check>,
    ) -> Result<std::result::Result<CertifiedLemmas, Verdict>> {
        let mut levels: Vec<usize> = Vec::new();
        let mut waves = Vec::<Vec<_>>::new();
        for (i, lemma) in graph.lemmas.iter().enumerate() {
            // Lowering resolves dependencies only against preceding declarations.
            let level = lemma
                .dependencies
                .iter()
                .map(|&i| levels[i] + 1)
                .max()
                .unwrap_or(0);
            levels.push(level);
            if level == waves.len() {
                waves.push(vec![]);
            }
            waves[level].push((i, lemma));
        }
        // Order by (dependency level, declaration order) so the earliest
        // failing root cause still reports first, while submitting every lemma
        // obligation in one ordered batch without inter-wave barriers.
        let mut tasks = Vec::new();
        let mut queries = Vec::new();
        for (i, lemma) in waves.into_iter().flatten() {
            for (kind, transition, assertions) in self.tasks(graph, lemma, system) {
                let (fields, proof_len) =
                    lemma_fields(design, graph, system, lemma, kind, plans.map(|p| &p[i]));
                let terms: Vec<_> = fields
                    .iter()
                    .flat_map(|(_, _, v)| [v.payload(), v.special()])
                    .collect();
                queries.push(Query::new(&assertions, &terms)?);
                tasks.push((lemma, kind, transition, fields, proof_len));
            }
        }
        let answers = solver.check_wave_ordered(&queries, "proof-", |s| s != Status::Unsat)?;
        for ((lemma, kind, transition, fields, proof_len), answer) in tasks.into_iter().zip(answers)
        {
            let answer = answer.expect("ordered wave completes through its first failure");
            let status = answer.status;
            let (proof_witness, lemma_rtl_witness) = if status == Status::Sat {
                let mut values = decode_fields(&fields, &answer.model)
                    .ok_or_else(|| Error("invalid state-lemma witness model".into()))?;
                let rtl = plans.map(|_| values.split_off(proof_len));
                (values, rtl)
            } else {
                (vec![], None)
            };
            checks.push(Check {
                obligation: Obligation::StateLemma,
                name: format!("lemma {}: {kind}", lemma.name),
                transition,
                answer,
                witness: vec![],
                proof_witness,
                lemma_rtl_witness,
            });
            if status != Status::Unsat {
                return Ok(Err(if status == Status::Sat {
                    Verdict::LemmaFailed
                } else {
                    Verdict::Inconclusive
                }));
            }
        }
        let entries = graph
            .lemmas
            .iter()
            .map(|l| {
                (
                    self.pre[&l.predicate].clone(),
                    self.post[&l.predicate].clone(),
                )
            })
            .collect();
        Ok(Ok(CertifiedLemmas { entries }))
    }
}

fn frames(kind: &str) -> &'static [Frame] {
    match kind {
        "preservation" => probes::BOTH,
        "post implication" => &[Frame::After],
        _ => &[Frame::Before],
    }
}

fn decode_fields(fields: &[probes::Framed], model: &[ModelValue]) -> Option<Vec<ProofValue>> {
    if model.len() != fields.len() * 2 {
        return None;
    }
    fields
        .iter()
        .zip(model.chunks_exact(2))
        .map(|(&(name, frame, _), rails)| {
            Some(ProofValue {
                name: name.into(),
                frame,
                bits: probes::read_bits(rails)?,
            })
        })
        .collect()
}

// Keep whole frame pairs (both rails must be bit-vectors), so RTL pre/post
// observations remain adjacent even if an unobservable field is skipped.
fn packed_frames<'a>(
    field: probes::Field<'a>,
    frames: &'static [Frame],
) -> impl Iterator<Item = probes::Framed<'a>> {
    let packed = [field.1, field.2].iter().all(|v| {
        matches!(v.payload.sort(), Sort::Bits(_)) && matches!(v.special.sort(), Sort::Bits(_))
    });
    probes::framed(field, frames).filter(move |_| packed)
}

fn lemma_fields<'a>(
    design: &'a Design,
    graph: &'a Graph,
    sys: &'a TransitionSystem,
    lemma: &'a StateLemma,
    kind: &str,
    plan: Option<&'a ExprProbes>,
) -> (Vec<probes::Framed<'a>>, usize) {
    let frames = frames(kind);
    let mut fields: Vec<_> = packed_frames(
        (
            &lemma.name,
            &sys.pre_expressions[&lemma.predicate],
            &sys.post_expressions[&lemma.predicate],
        ),
        frames,
    )
    .collect();
    let Some(plan) = plan else {
        let proof_len = fields.len();
        return (fields, proof_len);
    };
    let (_, refs) = probes::references(design, &[lemma.predicate]);
    for o in graph
        .observations()
        .iter()
        .filter(|o| refs.contains(&o.variable))
    {
        // A schedule choice only has a source frame on an actual step.
        let visible = if o.kind == "schedule_before" {
            if kind != "preservation" {
                continue;
            }
            &[Frame::Before]
        } else {
            frames
        };
        let (a, b) = &sys.observations[&o.variable];
        fields.extend(packed_frames(
            (&design.variable(o.variable).name, a, b),
            visible,
        ));
    }
    for g in graph.ghosts().iter().filter(|g| {
        refs.contains(&g.variable) && !design.variable(g.variable).ty.is_unpacked_storage()
    }) {
        let (a, b) = &sys.observations[&g.variable];
        fields.extend(packed_frames((&g.name, a, b), frames));
    }
    let proof_len = fields.len();
    fields.extend(plan.bound(sys).flat_map(|f| packed_frames(f, frames)));
    (fields, proof_len)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn explain(
    graph: &Graph,
    sys: &mut TransitionSystem,
    solver: &Portfolio,
    initial: &BoolTerm,
    domain: &BoolTerm,
    environment: &BoolTerm,
    plans: &[ExprProbes],
    check: &Check,
    result: &mut serde_json::Value,
) {
    let Some((name, kind)) = check
        .name
        .strip_prefix("lemma ")
        .and_then(|s| s.rsplit_once(": "))
    else {
        return;
    };
    let Some(index) = graph.lemmas.iter().position(|l| l.name == name) else {
        return;
    };
    let lemma = &graph.lemmas[index];
    let frames = frames(kind);
    if let Some(rtl) = &check.lemma_rtl_witness {
        if plans[index].omitted > 0 {
            result["omitted_signals"] = plans[index].omitted.into();
        }
        probes::format_rtl_signals(
            result,
            rtl.chunks_exact(frames.len()).map(|pair| {
                (
                    pair[0].name.clone(),
                    pair[0].bits.clone(),
                    pair.get(1).map(|p| p.bits.clone()),
                    true,
                )
            }),
        );
        if kind == "preservation" {
            // Neither the failed predicate nor any later lemma was certified.
            let reach = super::reachability::Context::global(
                solver,
                sys,
                graph,
                initial,
                domain,
                environment,
                &lemma.dependencies,
            );
            reach.explain(&mut sys.formula.clone(), plans[index].bound(sys), result);
        }
    }
}
