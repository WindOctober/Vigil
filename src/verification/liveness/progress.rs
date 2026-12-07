//! A known non-increasing unsigned tuple can drop only finitely often. Check
//! the equal-rank (or activation-free) suffix under the original fairness.
use super::*;
use crate::abstraction::{NodeId, RankCertificate};
use crate::solver::Answer;
use crate::verification::lemma::CertifiedLemmas;
use crate::vir::ExprId;
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};

type RankBase = (usize, BoolTerm);

// Bounds both recursive suffix decomposition and JSON nesting depth.
const MAX_SUFFIX_DEPTH: usize = 16;

/// Keep one representative per failed rank, up to four per SCC.
#[derive(Default)]
pub(super) struct Rejected {
    steps: Vec<Value>,
    omitted: usize,
    noted_nonincreasing: HashSet<RankBase>,
}
impl Rejected {
    fn accepts(&mut self, rank: &str) -> bool {
        if self.steps.len() == 4 || self.steps.iter().any(|r| r["rank"] == rank) {
            self.omitted += 1;
            return false;
        }
        true
    }
    pub fn finish(self, trials: &mut Vec<String>) -> Vec<Value> {
        if self.omitted > 0 {
            trials.push(format!(
                "(+{} more rank_order failures omitted)",
                self.omitted
            ));
        }
        self.steps
    }
}

// Taking this cell spends the single diagnostic slot across all clauses and SCCs.
pub(super) type Focal<'s> = std::cell::Cell<Option<reachability::Context<'s>>>;

pub(super) struct Checker<'a, 'r> {
    graph: &'a Graph,
    certified: &'a CertifiedLemmas,
    kept: &'a [bool],
    solver: &'a Portfolio,
    histories: &'a observations::ProofHistories,
    sample: &'a BoolTerm,
    probes: &'a CertificateProbes,
    target_atoms: &'a std::collections::BTreeSet<String>,
    focal: &'a Focal<'r>,
    split_budget: usize,
    samples_remaining: usize,
    // Triggers excluded on this suffix, never a premise on a sibling component.
    excluded: Vec<ExprId>,
    // Rank lemmas are fixed; only the admitted step relation varies across suffixes.
    nonincreasing: HashMap<RankBase, CheckedOrder<'a>>,
    // Ranks proved constant on this suffix only.
    stabilized_ranks: Vec<usize>,
    pub(super) equal_rank: Vec<Value>,
    pub(super) activations: Vec<Value>,
}

impl<'a, 'r> Checker<'a, 'r> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        graph: &'a Graph,
        certified: &'a CertifiedLemmas,
        kept: &'a [bool],
        solver: &'a Portfolio,
        histories: &'a observations::ProofHistories,
        sample: &'a BoolTerm,
        probes: &'a CertificateProbes,
        target_atoms: &'a std::collections::BTreeSet<String>,
        focal: &'a Focal<'r>,
    ) -> Self {
        Self {
            graph,
            certified,
            kept,
            solver,
            histories,
            sample,
            focal,
            split_budget: 64,
            probes,
            target_atoms,
            samples_remaining: 2,
            excluded: vec![],
            stabilized_ranks: vec![],
            nonincreasing: HashMap::new(),
            equal_rank: vec![],
            activations: vec![],
        }
    }

    fn prepare_order(
        &self,
        sys: &mut TransitionSystem,
        rank: &RankCertificate,
    ) -> Result<(RankOrder, BoolTerm), String> {
        let pairs = rank
            .components()
            .map(|(_, id)| (&sys.pre_expressions[&id], &sys.post_expressions[&id]))
            .collect::<Vec<_>>();
        let order =
            RankOrder::lexicographic(&mut sys.formula, &pairs).map_err(|e| e.to_string())?;
        let facts = self
            .certified
            .step_facts(&mut sys.formula, self.graph.rank_lemmas(rank));
        Ok((order, facts))
    }

    fn model_plan(
        &self,
        sys: &TransitionSystem,
        trial: &RankTrial,
        atoms: &BTreeSet<String>,
    ) -> observations::RankModelPlan {
        let rank = trial.rank;
        let components: Vec<_> = rank
            .components()
            .map(|(name, id)| (name, &sys.pre_expressions[&id], &sys.post_expressions[&id]))
            .collect();
        let rtl: Vec<_> = self.probes.ranks[&rank.name].bound(sys).collect();
        self.histories
            .rank_model_plan(&trial.strict, &components, &rtl, atoms)
    }

    fn observed_query(
        &self,
        sys: &TransitionSystem,
        trial: &mut RankTrial,
        atoms: &BTreeSet<String>,
    ) -> Result<Query, String> {
        let plan = self.model_plan(sys, trial, atoms);
        let query = Query::projected(&trial.assertions, &plan.terms).map_err(|e| e.to_string())?;
        trial.plan = Some(plan);
        Ok(query)
    }

    fn diagnostic(
        &self,
        sys: &TransitionSystem,
        trial: &RankTrial,
        first: &Answer,
    ) -> Result<Value, String> {
        let rank = trial.rank;
        let smt2 = first.smt2.as_deref();
        let speculative;
        let plan = match &trial.plan {
            Some(plan) => plan,
            None => {
                // A speculative nonincrease check can later become a retained failure.
                speculative = self.model_plan(sys, trial, self.target_atoms);
                &speculative
            }
        };
        let mut step = if first.model.len() == plan.terms.len() {
            plan.decode_rank_model(&first.model, smt2)?
        } else {
            match Query::projected(&trial.assertions, &plan.terms)
                .and_then(|q| self.solver.recorded(&q, "rank-model-"))
            {
                Ok(a) if a.status == Status::Sat && a.model.len() == plan.terms.len() => {
                    plan.decode_rank_model(&a.model, a.smt2.as_deref())?
                }
                _ => json!({"model":"unavailable", "smt2":smt2}),
            }
        };
        if step["rtl_signals"]
            .as_object()
            .is_some_and(|v| !v.is_empty())
            && let Some(ctx) = self.focal.take()
        {
            ctx.explain(
                &mut sys.formula.clone(),
                self.probes.ranks[&rank.name].bound(sys),
                &mut step,
            );
        }
        let omitted = self.probes.ranks[&rank.name].omitted;
        if omitted > 0 && step.get("rtl_signals").is_some() {
            step["omitted_signals"] = omitted.into();
        }
        Ok(step)
    }

    /// Return covering ranks in declaration order. An FG restriction or a recursive
    /// suffix changes `base`; a pure-GF probe changes only the strict trigger.
    fn check_nonincreasing(
        &mut self,
        sys: &mut TransitionSystem,
        region: &[usize],
        bases: &[BoolTerm],
        skip_trivial_equal: bool,
        record: bool,
    ) -> Result<Vec<Vec<RankBase>>, String> {
        let mut by_base = vec![];
        let mut pending = vec![];
        let mut queries = vec![];
        for base in bases {
            let mut keys = vec![];
            for (i, rank) in self.graph.ranks().iter().enumerate() {
                if rank.activation.is_some()
                    || !covers(rank, region)
                    || self.stabilized_ranks.contains(&i)
                {
                    continue;
                }
                let key = (i, base.clone());
                if let Some(checked) = self.nonincreasing.get(&key) {
                    if skip_trivial_equal && checked.order.equal == sys.formula.boolean(true) {
                        continue;
                    }
                } else {
                    let (order, facts) = self.prepare_order(sys, rank)?;
                    if skip_trivial_equal && order.equal == sys.formula.boolean(true) {
                        continue;
                    }
                    let mut trial =
                        RankTrial::new(&mut sys.formula, rank, base, &order, &facts, None);
                    queries.push(if record {
                        self.observed_query(sys, &mut trial, self.target_atoms)?
                    } else {
                        decision(&trial.assertions)?
                    });
                    pending.push((key.clone(), order, trial));
                }
                keys.push(key);
            }
            by_base.push(keys);
        }
        let answers = self
            .solver
            .check_batch(&queries, "rank-", |_| false)
            .map_err(|e| e.to_string())?;
        for ((key, order, mut trial), answer) in pending.into_iter().zip(answers) {
            let answer = answer.expect("nonincreasing batch never stops early");
            if answer.status != Status::Sat {
                trial.plan = None;
            }
            self.nonincreasing.insert(
                key,
                CheckedOrder {
                    order,
                    trial,
                    answer,
                },
            );
        }
        Ok(by_base)
    }

    fn note_nonincreasing(
        &self,
        sys: &TransitionSystem,
        keys: &[RankBase],
        trials: &mut Vec<String>,
        rejected: &mut Rejected,
    ) -> Result<(), String> {
        for key in keys {
            let CheckedOrder { trial, answer, .. } = &self.nonincreasing[key];
            if answer.status == Status::Unsat || !rejected.noted_nonincreasing.insert(key.clone()) {
                continue;
            }
            let rank = &trial.rank.name;
            if answer.status != Status::Sat {
                note_trial(trials, &format!("{rank} nonincreasing"), answer);
            } else if rejected.accepts(rank) {
                let step = self.diagnostic(sys, trial, answer)?;
                rejected
                    .steps
                    .push(json!({"obligation":"rank_nonincreasing","rank":rank,"step":step}));
            }
        }
        Ok(())
    }

    /// A required event must be absent or force a well-founded decrease.
    /// This base case needs no further suffix argument.
    #[allow(clippy::too_many_arguments)]
    fn direct(
        &mut self,
        sys: &mut TransitionSystem,
        region: &[usize],
        base: &BoolTerm,
        justice: &[Event],
        trials: &mut Vec<String>,
        rejected: &mut Rejected,
    ) -> Result<Option<String>, String> {
        let facts = self.certified.step_facts(
            &mut sys.formula,
            &self.graph.region_lemmas(region, self.kept),
        );
        let queries = justice
            .iter()
            .map(|(_, trigger, _)| decision(&[base.clone(), facts.clone(), trigger.clone()]))
            .collect::<Result<Vec<_>, _>>()?;
        let answers = self
            .solver
            .check_batch(&queries, "proof-", |s| s == Status::Unsat)
            .map_err(|e| e.to_string())?;
        drop(queries);
        for ((name, ..), answer) in justice.iter().zip(answers) {
            if let Some(answer) = answer {
                if answer.status == Status::Unsat {
                    return Ok(Some(format!("{name} excluded")));
                }
                note_trial(trials, name, &answer);
            }
        }
        if justice.is_empty() {
            return Ok(None);
        }
        let keys = self
            .check_nonincreasing(sys, region, std::slice::from_ref(base), false, true)?
            .pop()
            .unwrap();
        let passing: Vec<_> = keys
            .iter()
            .map(|k| &self.nonincreasing[k])
            .filter(|r| r.answer.status == Status::Unsat)
            .collect();
        let mut tasks = vec![];
        for event in justice {
            for checked in &passing {
                tasks.push((
                    event,
                    RankTrial::strict_only(&mut sys.formula, checked, &event.1),
                ));
            }
        }
        let queries = tasks
            .iter_mut()
            .map(|(event, trial)| {
                self.observed_query(
                    sys,
                    trial,
                    if event.2.is_empty() {
                        self.target_atoms
                    } else {
                        &event.2
                    },
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let answers = self
            .solver
            .check_batch(&queries, "rank-", |s| s == Status::Unsat)
            .map_err(|e| e.to_string())?;
        drop(queries);
        if let Some(i) = first_proved(&answers) {
            let ((name, ..), trial) = &tasks[i];
            return Ok(Some(format!("{} decreases on {name}", trial.rank.name)));
        }
        for (((name, ..), trial), answer) in tasks.into_iter().zip(answers) {
            let answer = answer.expect("no rank stopped the batch");
            let rank = &trial.rank.name;
            if answer.status != Status::Sat {
                note_trial(trials, &format!("{rank} on {name}"), &answer);
            } else if rejected.accepts(rank) {
                let step = self.diagnostic(sys, &trial, &answer)?;
                rejected
                    .steps
                    .push(json!({"obligation":"rank_order","rank":rank,"event":name,"step":step}));
            }
        }
        self.note_nonincreasing(sys, &keys, trials, rejected)?;
        Ok(None)
    }

    /// One wave per inference across sibling alternatives. Only query results
    /// are shared; a branch never changes another branch's suffix premises.
    fn probe_branches(
        &mut self,
        sys: &mut TransitionSystem,
        region: &[usize],
        base: &BoolTerm,
        justice: &[Event],
        constraints: &[CompiledStreett],
    ) -> Result<Vec<Vec<bool>>, String> {
        let facts = self.certified.step_facts(
            &mut sys.formula,
            &self.graph.region_lemmas(region, self.kept),
        );
        let mut dead: Vec<_> = constraints
            .iter()
            .map(|c| vec![false; c.branches.len()])
            .collect();
        let mut branches = vec![];
        let mut queries = vec![];
        let mut owners = vec![];
        for (i, c) in constraints.iter().enumerate() {
            for (j, b) in c.branches.iter().enumerate() {
                let restricted = if b.has_fg {
                    sys.formula.and(base.clone(), b.fg_step.clone())
                } else {
                    base.clone()
                };
                let events: Vec<_> =
                    b.gf.iter()
                        .chain(if b.has_fg { justice } else { &[] })
                        .collect();
                for event in &events {
                    queries.push(decision(&[
                        restricted.clone(),
                        facts.clone(),
                        event.1.clone(),
                    ])?);
                    owners.push((i, j));
                }
                branches.push(((i, j), restricted, events));
            }
        }
        let solver = self.solver;
        let eliminate = |dead: &mut [Vec<bool>],
                         queries: &[Query],
                         owners: Vec<(usize, usize)>,
                         label|
         -> Result<(), String> {
            let answers = solver
                .check_batch(queries, label, |_| false)
                .map_err(|e| e.to_string())?;
            for ((i, j), answer) in owners.into_iter().zip(answers) {
                dead[i][j] |= answer.expect("full branch wave").status == Status::Unsat;
            }
            Ok(())
        };
        eliminate(&mut dead, &queries, owners, "proof-")?;
        drop(queries);
        if dead.iter().any(|row| row.iter().all(|&d| d)) {
            return Ok(dead);
        }
        branches.retain(|((i, j), _, events)| !dead[*i][*j] && !events.is_empty());
        let mut indices = HashMap::new();
        let mut bases = vec![];
        for (_, base, _) in &branches {
            indices.entry(base.clone()).or_insert_with(|| {
                bases.push(base.clone());
                bases.len() - 1
            });
        }
        let keys = self.check_nonincreasing(sys, region, &bases, false, false)?;
        let mut queries = vec![];
        let mut owners = vec![];
        for (owner, base, events) in branches {
            for event in events {
                for key in &keys[indices[&base]] {
                    let checked = &self.nonincreasing[key];
                    if checked.answer.status == Status::Unsat {
                        let trial = RankTrial::strict_only(&mut sys.formula, checked, &event.1);
                        queries.push(decision(&trial.assertions)?);
                        owners.push(owner);
                    }
                }
            }
        }
        eliminate(&mut dead, &queries, owners, "rank-")?;
        Ok(dead)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn exclude(
        &mut self,
        sys: &mut TransitionSystem,
        region: &[usize],
        base: &BoolTerm,
        justice: &[Event],
        streett: &[CompiledStreett],
        trials: &mut Vec<String>,
        rejected: &mut Rejected,
    ) -> Result<Option<String>, String> {
        if let Some(reason) = self.direct(sys, region, base, justice, trials, rejected)? {
            return Ok(Some(reason));
        }
        let mut justice = justice.to_vec();
        let mut remaining = streett.to_vec();
        // Dropping branches is local to this SCC and its current suffix. A
        // forced GF adds a required event; a forced FG changes the edge graph.
        while !remaining.is_empty() {
            let mut forced = vec![];
            let mut unresolved = vec![];
            let eliminated = self.probe_branches(sys, region, base, &justice, &remaining)?;
            for (mut constraint, dead) in remaining.into_iter().zip(eliminated) {
                let mut survivors: Vec<_> = constraint
                    .branches
                    .drain(..)
                    .zip(dead)
                    .filter_map(|(b, dead)| (!dead).then_some(b))
                    .collect();
                match survivors.len() {
                    0 => return Ok(Some(format!("Streett {} excluded", constraint.name))),
                    1 => forced.push(survivors.pop().unwrap()),
                    _ => {
                        constraint.branches = survivors;
                        unresolved.push(constraint);
                    }
                }
            }
            remaining = unresolved;
            if forced.is_empty() {
                break;
            }
            // Every survivor of a unit is necessary on the *same* bad run.
            // Apply units together, recomputing the suffix graph only once.
            if forced.iter().any(|b| b.has_fg) {
                return self.with_branches(
                    sys, region, base, &justice, &remaining, &forced, trials, rejected,
                );
            }
            // direct(base, b.gf) just failed for each of these pure-GF units.
            justice.extend(forced.into_iter().flat_map(|b| b.gf));
        }
        if self.stabilized_ranks.len() + self.excluded.len() >= MAX_SUFFIX_DEPTH {
            trials.push("suffix recursion depth limit reached".into());
        } else {
            // A finite known, non-increasing tuple can drop only finitely often. Every infinite
            // run therefore has a suffix consisting entirely of equal-rank steps.
            let keys = self
                .check_nonincreasing(sys, region, std::slice::from_ref(base), true, true)?
                .pop()
                .unwrap();
            if let Some(key) = keys
                .iter()
                .find(|k| self.nonincreasing[k].answer.status == Status::Unsat)
            {
                let checked = &self.nonincreasing[key];
                let rank = checked.trial.rank;
                let index = key.0;
                let residual = sys.formula.and(base.clone(), checked.order.equal.clone());
                self.stabilized_ranks.push(index);
                let result =
                    self.exclude_suffix(sys, region, &residual, &justice, &remaining, None);
                self.stabilized_ranks.pop();
                let (complete, components) = result?;
                let mut report = json!({"rank":rank.name, "nonincreasing":"Unsat", "equal_rank_components":components});
                if !complete {
                    report["obligation"] = "equal_rank_recurrence".into();
                    report["next_check"] = "Non-increasing order passed, but an equal-rank sub-SCC survived. Inspect equal_rank_components for a missing fairness or descent argument.".into();
                }
                self.equal_rank.push(report);
                if complete {
                    return Ok(Some(format!(
                        "{} stabilizes and excludes all equal-rank components",
                        rank.name
                    )));
                }
            } else {
                self.note_nonincreasing(sys, &keys, trials, rejected)?;
            }
            let mut tasks = vec![];
            for rank in self.graph.ranks().iter().filter(|r| covers(r, region)) {
                let Some(activation) = rank.activation.filter(|id| !self.excluded.contains(id))
                else {
                    continue;
                };
                let active = sys
                    .formula
                    .is_true(sys.pre_expressions[&activation].clone());
                let trigger = sys.formula.and(self.sample.clone(), active);
                let (order, facts) = self.prepare_order(sys, rank)?;
                tasks.push((
                    activation,
                    RankTrial::new(&mut sys.formula, rank, base, &order, &facts, Some(&trigger)),
                ));
            }
            // Failures preceding the first success are part of the activation report.
            let queries = tasks
                .iter_mut()
                .map(|(_, trial)| self.observed_query(sys, trial, self.target_atoms))
                .collect::<Result<Vec<_>, _>>()?;
            let answers = self
                .solver
                .check_wave_ordered(&queries, "rank-", |s| s == Status::Unsat)
                .map_err(|e| e.to_string())?;
            drop(queries);
            for ((activation, trial), answer) in tasks.into_iter().zip(answers) {
                let answer = answer.expect("ordered wave completes through its first success");
                let rank = trial.rank;
                let order = answer.status;
                let mut report = json!({"rank":rank.name,"order_violation":format!("{order:?}")});
                if order != Status::Unsat {
                    report["obligation"] = "rank_order".into();
                    if order == Status::Sat {
                        report["local_step_reachability_unchecked"] =
                            self.diagnostic(sys, &trial, &answer)?;
                    } else if let Some(path) = answer.smt2 {
                        report["solver_query"] = json!({"smt2":path});
                    }
                    self.activations.push(report);
                    continue;
                }
                let trigger = trial.strict;
                let inactive = sys.formula.not(trigger);
                let residual = sys.formula.and(base.clone(), inactive);
                self.excluded.push(activation);
                let result = self.exclude_suffix(
                    sys,
                    region,
                    &residual,
                    &justice,
                    &remaining,
                    Some(activation),
                );
                self.excluded.pop();
                let (complete, components) = result?;
                if !components.is_empty() {
                    report["inactive_components"] = components.into();
                }
                if !complete {
                    report["obligation"] = "activation_recurrence".into();
                }
                self.activations.push(report);
                if complete {
                    return Ok(Some(format!(
                        "{} decreases on a recurrent activation",
                        rank.name
                    )));
                }
                // Every bad infinite execution has a suffix without this trigger.
                // Other certificates have already been tried on that weaker proof
                // obligation; do not enumerate permutations of the same ranks.
                break;
            }
        }
        if let Some((i, _)) = remaining
            .iter()
            .enumerate()
            .min_by_key(|(_, s)| (s.branches.len(), !s.branches.iter().any(|b| b.has_fg)))
        {
            if self.split_budget == 0 {
                trials.push("streett split budget exhausted".into());
                return Ok(None);
            }
            self.split_budget -= 1;
            let constraint = remaining.remove(i);
            for b in &constraint.branches {
                if self
                    .with_branches(
                        sys,
                        region,
                        base,
                        &justice,
                        &remaining,
                        std::slice::from_ref(b),
                        trials,
                        rejected,
                    )?
                    .is_none()
                {
                    return Ok(None);
                }
            }
            return Ok(Some(format!(
                "Streett {} excluded by split",
                constraint.name
            )));
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn with_branches(
        &mut self,
        sys: &mut TransitionSystem,
        region: &[usize],
        base: &BoolTerm,
        justice: &[Event],
        remaining: &[CompiledStreett],
        branches: &[CompiledBranch],
        trials: &mut Vec<String>,
        rejected: &mut Rejected,
    ) -> Result<Option<String>, String> {
        let mut events = justice.to_vec();
        events.extend(branches.iter().flat_map(|b| b.gf.iter().cloned()));
        if !branches.iter().any(|b| b.has_fg) {
            return self.exclude(sys, region, base, &events, remaining, trials, rejected);
        }
        let residual = branches
            .iter()
            .filter(|b| b.has_fg)
            .fold(base.clone(), |p, b| sys.formula.and(p, b.fg_step.clone()));
        let labels = branches
            .iter()
            .map(|b| b.label.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        for (part, inside) in cyclic_suffixes(
            self.graph,
            self.certified,
            self.solver,
            sys,
            region,
            self.kept,
            &residual,
        )? {
            if self
                .exclude(sys, &part, &inside, &events, remaining, trials, rejected)?
                .is_none()
            {
                trials.push(format!("Streett {labels} not excluded"));
                return Ok(None);
            }
        }
        Ok(Some(format!("Streett {labels} excluded")))
    }

    fn exclude_suffix(
        &mut self,
        sys: &mut TransitionSystem,
        region: &[usize],
        residual: &BoolTerm,
        justice: &[Event],
        streett: &[CompiledStreett],
        activation: Option<ExprId>,
    ) -> Result<(bool, Vec<Value>), String> {
        let mut complete = true;
        let mut components = vec![];
        for (part, inside) in cyclic_suffixes(
            self.graph,
            self.certified,
            self.solver,
            sys,
            region,
            self.kept,
            residual,
        )? {
            let mut attempts = vec![];
            let mut rejected = Rejected::default();
            let start = self.activations.len();
            let equal_start = self.equal_rank.len();
            let reason = self.exclude(
                sys,
                &part,
                &inside,
                justice,
                streett,
                &mut attempts,
                &mut rejected,
            )?;
            let children = self.activations.split_off(start);
            let mut entry =
                json!({"scc":part.iter().map(|&n|&self.graph.nodes()[n].name).collect::<Vec<_>>()});
            let equal_children = self.equal_rank.split_off(equal_start);
            if !equal_children.is_empty() {
                entry["equal_rank"] = equal_children.into();
            }
            if !children.is_empty() {
                entry["activations"] = children.into();
            }
            if let Some(reason) = reason {
                entry["proved_by"] = reason.into();
                components.push(entry);
                continue;
            }
            complete = false;
            let rejected = rejected.finish(&mut attempts);
            if !attempts.is_empty() {
                entry["attempts"] = attempts.into();
            }
            if !rejected.is_empty() {
                entry["local_steps_reachability_unchecked"] = rejected.into();
            } else if let Some(activation) = activation
                && self.samples_remaining > 0
            {
                self.samples_remaining -= 1;
                let facts = self.certified.step_facts(
                    &mut sys.formula,
                    &self.graph.region_lemmas(&part, self.kept),
                );
                let inside = sys.formula.and(inside, facts);
                if let Some(step) = self.probes.activations[&activation].sample_step(
                    self.graph,
                    self.solver,
                    sys,
                    &part,
                    &inside,
                    self.sample,
                ) {
                    entry["sampled_step_reachability_unchecked"] = step;
                }
            }
            components.push(entry);
        }
        Ok((complete, components))
    }
}

struct CheckedOrder<'a> {
    order: RankOrder,
    trial: RankTrial<'a>,
    answer: Answer,
}

struct RankTrial<'a> {
    rank: &'a RankCertificate,
    assertions: [BoolTerm; 3],
    strict: BoolTerm,
    plan: Option<observations::RankModelPlan>,
}

impl<'a> RankTrial<'a> {
    fn new(
        f: &mut Formula,
        rank: &'a RankCertificate,
        base: &BoolTerm,
        order: &RankOrder,
        facts: &BoolTerm,
        trigger: Option<&BoolTerm>,
    ) -> Self {
        let holds = match trigger {
            Some(t) => order.holds(f, t.clone()),
            None => order.nonincreasing_holds(f),
        };
        Self {
            rank,
            assertions: [base.clone(), facts.clone(), f.not(holds)],
            plan: None,
            strict: trigger.cloned().unwrap_or_else(|| f.boolean(false)),
        }
    }

    /// Strict lexicographic descent implies nonincrease. Once knownness and
    /// nonincrease are proved, only triggered equal-rank steps can violate holds().
    fn strict_only(f: &mut Formula, checked: &CheckedOrder<'a>, trigger: &BoolTerm) -> Self {
        debug_assert_eq!(checked.answer.status, Status::Unsat);
        let [base, facts, _] = &checked.trial.assertions;
        let not_decreasing = f.not(checked.order.decreasing.clone());
        Self {
            rank: checked.trial.rank,
            assertions: [
                base.clone(),
                facts.clone(),
                f.and(trigger.clone(), not_decreasing),
            ],
            plan: None,
            strict: trigger.clone(),
        }
    }
}

fn decision(assertions: &[BoolTerm]) -> Result<Query, String> {
    Query::new(assertions, &[]).map_err(|e| e.to_string())
}

fn first_proved(answers: &[Option<Answer>]) -> Option<usize> {
    answers
        .iter()
        .position(|a| a.as_ref().is_some_and(|a| a.status == Status::Unsat))
}

fn note_trial(trials: &mut Vec<String>, name: &str, a: &Answer) {
    if !a.status.is_definite() {
        let path = a
            .smt2
            .as_ref()
            .map(|p| format!(" ({})", p.display()))
            .unwrap_or_default();
        let mem = a
            .memory_limit_reason()
            .map(|reason| format!(" ({reason})"))
            .unwrap_or_default();
        trials.push(format!("{name}: {:?}{mem}{path}", a.status));
    }
}

pub(super) fn cyclic_suffixes(
    graph: &Graph,
    certified: &CertifiedLemmas,
    solver: &Portfolio,
    sys: &mut TransitionSystem,
    region: &[usize],
    kept: &[bool],
    residual: &BoolTerm,
) -> Result<Vec<(Vec<usize>, BoolTerm)>, String> {
    let admitted: Vec<_> = (0..graph.nodes().len())
        .map(|n| region.contains(&n))
        .collect();
    let mut suffix_kept = vec![false; graph.edges().len()];
    let mut self_loop = vec![false; admitted.len()];
    let mut edges = Vec::new();
    let mut queries = Vec::new();
    for (i, e) in graph.edges().iter().enumerate() {
        if kept[i] && admitted[e.from.0] && admitted[e.to.0] {
            let path = edge_step(graph, sys, e);
            let facts = certified.step_facts(&mut sys.formula, graph.edge_lemmas(i));
            queries.push(decision(&[residual.clone(), path, facts])?);
            edges.push((i, e));
        }
    }
    let answers = solver
        .check_batch(&queries, "proof-", |_| false)
        .map_err(|e| e.to_string())?;
    for ((i, e), answer) in edges.into_iter().zip(answers) {
        suffix_kept[i] = answer.unwrap().status != Status::Unsat;
        self_loop[e.from.0] |= suffix_kept[i] && e.from == e.to;
    }
    // A fair suffix may begin after an arbitrary finite prefix (including
    // previous activations). Do not restrict roots to initial nodes.
    let mut parts = vec![];
    for part in scc::filtered(graph, &admitted, false, |i| suffix_kept[i]) {
        if part.len() == 1 && !self_loop[part[0]] {
            continue;
        }
        let paths = internal_steps(graph, sys, &part, &suffix_kept);
        let inside = sys.formula.and(residual.clone(), paths);
        parts.push((part, inside));
    }
    Ok(parts)
}

fn covers(rank: &RankCertificate, region: &[usize]) -> bool {
    region.iter().all(|&n| rank.region.contains(&NodeId(n)))
}
