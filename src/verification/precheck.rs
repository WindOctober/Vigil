//! Control-first reachability prechecks for pruning infeasible proof-node steps.
use crate::{
    abstraction::{Graph, NodeId},
    solver::{Portfolio, Query, Status},
    symbolic::{
        formula::{BoolTerm, Node, reachable},
        transition::TransitionSystem,
    },
};
use serde_json::{Value, json};
use std::collections::HashSet;

pub(super) struct Control {
    pub step: BoolTerm,
    pub before: BoolTerm,
    pub after: BoolTerm,
    stage: String,
    equations: usize,
}

impl Control {
    pub fn stages(
        graph: &Graph,
        node: NodeId,
        sys: &mut TransitionSystem,
        schedule: &BoolTerm,
    ) -> Vec<Self> {
        // Only the original region predicate selects registers; a large attached
        // invariant is not the control predicate. Use the bound formula, so aliases
        // and combinational drivers have the same meaning as in the full query.
        let id = graph.region_predicate(node);
        let state = &sys.pre_expressions[&id];
        let f = &mut sys.formula;
        let mut step = schedule.clone();
        let mut chosen = HashSet::new();
        let mut stages = Vec::new();
        let before = f.is_true(state.clone());
        let after = f.is_true(sys.post_expressions[&id].clone());
        for (label, expr) in std::iter::once(("endpoint", id)).chain(
            graph.nodes()[node.0]
                .precheck_support
                .iter()
                .map(|(name, id)| (name.as_str(), *id)),
        ) {
            let value = &sys.pre_expressions[&expr];
            let roots = [value.payload(), value.special()];
            let support: HashSet<_> = reachable(&roots)
                .into_iter()
                .filter(|t| matches!(t.node(), Node::Input(_)))
                .collect();
            let count = chosen.len();
            for u in &sys.updates {
                if (support.contains(&u.before.payload()) || support.contains(&u.before.special()))
                    && chosen.insert(u.signal)
                {
                    // This is precisely a conjunct installed by transition::assembly.
                    let eq = f.same_value(u.after.clone(), u.value.clone());
                    step = f.and(step, eq);
                }
            }
            if stages.is_empty() || chosen.len() != count {
                stages.push(Self {
                    step: step.clone(),
                    stage: label.into(),
                    equations: chosen.len(),
                    before: before.clone(),
                    after: after.clone(),
                });
            }
        }
        stages
    }

    pub fn check(
        &self,
        solver: &Portfolio,
        limit: std::time::Duration,
        query: crate::solver::Result<Query>,
    ) -> Result<(bool, Value), String> {
        Ok(self.check_batch(solver, limit, [query])?.pop().unwrap())
    }

    pub fn check_batch(
        &self,
        solver: &Portfolio,
        limit: std::time::Duration,
        queries: impl IntoIterator<Item = crate::solver::Result<Query>>,
    ) -> Result<Vec<(bool, Value)>, String> {
        let solver = solver.short(limit);
        let mut built = vec![];
        let order: Vec<_> = queries
            .into_iter()
            .map(|q| q.map(|q| built.push(q)))
            .collect();
        let answers = solver
            .check_batch(&built, "control-", |_| false)
            .map_err(|e| e.to_string())?;
        let mut solved = built.iter().zip(answers);
        Ok(order
            .into_iter()
            .map(|result| {
                if let Err(e) = result {
                    return (
                        false,
                        json!({"status":"not_built","fallback":true,"reason":e.to_string()}),
                    );
                }
                let (query, answer) = solved.next().unwrap();
                let answer = answer.expect("control wave never stops early");
                let status = answer.status;
                (
                    status == Status::Unsat,
                    json!({"stage":self.stage,"status":format!("{status:?}"),
            "nodes":query.node_count(),"rtl_updates":self.equations,
            "timeout_ms":solver.timeout().as_millis(),"smt2":answer.smt2}),
                )
            })
            .collect())
    }
}
