//! A small projection of one admitted *sampled step*, not a reachable lasso.
use super::super::probes::{self, BOTH, ExprProbes};
use super::*;
use crate::{
    solver::ModelValue,
    symbolic::formula::Term,
    vir::{BinaryOp, Design, ExprId, ExprKind},
};
use serde_json::{Value, json};

pub(super) struct Probes(ExprProbes);

impl Probes {
    pub fn ids(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.0.ids()
    }

    pub fn select(design: &Design, root: ExprId) -> Self {
        // Alternatives follow the certificate's left-to-right OR order. Limit
        // the projection, not the predicate or the SMT assertions.
        let mut probes = vec![("activation".into(), root)];
        let mut todo = vec![root];
        while let Some(id) = todo.pop() {
            match design.expression(id).kind {
                ExprKind::Binary {
                    op: BinaryOp::LogicalOr,
                    left,
                    right,
                } => todo.extend([right, left]),
                _ if id != root => {
                    probes.push((format!("alternative[{}]", probes.len() - 1), id));
                    if probes.len() == 5 {
                        break;
                    }
                }
                _ => (),
            }
        }
        let mut rtl = ExprProbes::select(design, &[root], probes::LIMIT);
        rtl.fields.splice(..0, probes);
        Self(rtl)
    }

    pub fn sample_step(
        &self,
        graph: &Graph,
        solver: &Portfolio,
        sys: &mut TransitionSystem,
        region: &[usize],
        inside: &BoolTerm,
        sample: &BoolTerm,
    ) -> Option<Value> {
        let edges: Vec<_> = graph
            .edges()
            .iter()
            .filter(|e| region.contains(&e.from.0) && region.contains(&e.to.0))
            .collect();
        let mut terms: Vec<Term> = edges
            .iter()
            .map(|e| edge_step(graph, sys, e).into())
            .collect();
        let fields: Vec<_> = self
            .0
            .bound(sys)
            .filter(|(_, a, _)| a.width() <= 64)
            .collect();
        terms.extend(probes::terms(&fields, BOTH));
        // Optional evidence cannot change a proof verdict or exhaust its query
        // size limit. All reported fields and the selected edge share one model.
        let q = Query::new(&[inside.clone(), sample.clone()], &terms).ok()?;
        let answer = solver.check(&q).ok()?;
        if answer.status != Status::Sat || answer.model.len() != terms.len() {
            return None;
        }
        let (paths, values) = answer.model.split_at(edges.len());
        let e = edges[paths
            .iter()
            .position(|v| matches!(v, ModelValue::Bool(true)))?];
        let mut result = json!({"edge":e.name,"from":graph.nodes()[e.from.0].name,
            "to":graph.nodes()[e.to.0].name,"values":{}});
        let mut unknowns = Vec::new();
        for ((name, _, _), v) in fields.into_iter().zip(values.chunks_exact(4)) {
            let pre = probes::read_bits(&v[..2])?;
            let post = probes::read_bits(&v[2..])?;
            if probes::unknown(&pre) || probes::unknown(&post) {
                unknowns.push(name);
            }
            result["values"][name] = probes::compact(&pre, Some(&post));
        }
        if self.0.omitted > 0 {
            result["omitted_signals"] = self.0.omitted.into();
        }
        if !unknowns.is_empty() {
            result["unknown_signals"] = json!(unknowns);
        }
        Some(result)
    }
}
