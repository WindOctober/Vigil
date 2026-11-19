//! Read-only proof bindings and local ranking diagnostics. Neither supplies
//! premises: every boundary value comes from the fixed product transition.
use super::*;
use crate::logic::cancellation::Observations;
use crate::solver::ModelValue;
use crate::symbolic::logic::Logic;
use serde_json::{Value, json};

type Cells = BTreeMap<String, (BoolTerm, BoolTerm)>;

pub(super) struct ProofHistories<'a> {
    pub reduction: &'a Cells,
    pub source: &'a Observations,
}

impl ProofHistories<'_> {
    pub fn bind(
        &self,
        model: &LoweredModel,
        source: &SourceContract,
        sys: &mut TransitionSystem,
        initial: &mut BoolTerm,
        step: &mut BoolTerm,
    ) -> Result<(), String> {
        let design = &model.design.design;
        let f = &mut sys.formula;
        for obs in model.graph.observations() {
            let (pre, post) = sys
                .observations
                .get(&obs.variable)
                .ok_or("missing observation")?;
            let (a, b) = if obs.kind == "sampled_operand" {
                let (operand, timing) = source
                    .sampled_operand(design, &obs.target)
                    .ok_or_else(|| format!("expected a sampled-value AP: {}", obs.target))?;
                let clock = crate::environment::clock(design, timing)?;
                let h = sys
                    .histories
                    .iter()
                    .find(|h| h.expression == operand && (h.clock, h.edge) == clock)
                    .ok_or("sampled operand has no bound RTL history")?;
                // A two-state alias would silently exclude reachable X/Z histories.
                let (width, _, four) =
                    crate::symbolic::logic::shape(&design.variable(obs.variable).ty)
                        .map_err(|e| e.to_string())?;
                if !four || width != h.before.width() {
                    return Err(format!(
                        "sampled_operand {} requires a {}-bit four-state alias",
                        obs.target,
                        h.before.width()
                    ));
                }
                (h.before.clone(), h.after.clone())
            } else {
                let (a, b) = match obs.kind.as_str() {
                    "history" => self.reduction.get(&obs.target),
                    "cancel_history" => self.source.histories.get(&obs.target),
                    _ => None,
                }
                .filter(|_| pre.width() == 1)
                .ok_or_else(|| {
                    format!("invalid one-bit {} observation: {}", obs.kind, obs.target)
                })?;
                (f.logic_from_bool(a.clone()), f.logic_from_bool(b.clone()))
            };
            let pre = f.same_value(pre.clone(), a);
            let post = f.same_value(post.clone(), b);
            *initial = f.and(initial.clone(), pre.clone());
            *step = f.and(step.clone(), pre);
            *step = f.and(step.clone(), post);
        }
        sys.observations_bound = model.graph.observations().len() == sys.observations.len();
        Ok(())
    }

    /// Read all fields from the very model that rejected the rank. A SAT
    /// sample here need not be reachable, nor does it refute the property.
    pub fn check_rank(
        &self,
        solver: &Portfolio,
        assertions: &[BoolTerm],
        strict: &BoolTerm,
        pre: &Logic,
        post: &Logic,
    ) -> Result<(Status, Option<Value>), String> {
        let mut terms = vec![
            strict.clone().into(),
            pre.payload(),
            pre.special(),
            post.payload(),
            post.special(),
        ];
        let mut labels = Vec::new();
        for (kind, histories) in [
            ("history", self.reduction),
            ("cancel_history", &self.source.histories),
        ] {
            for (name, (a, b)) in histories {
                labels.extend([format!("{kind}.{name}.pre"), format!("{kind}.{name}.post")]);
                terms.extend([a.clone().into(), b.clone().into()]);
            }
        }
        for (name, value) in &self.source.atoms {
            labels.push(name.clone());
            terms.push(value.clone().into());
        }
        let q = Query::new(assertions, &terms).map_err(|e| e.to_string())?;
        let answer = solver.check(&q).map_err(|e| e.to_string())?;
        if answer.status != Status::Sat {
            return Ok((answer.status, None));
        }
        let [
            ModelValue::Bool(strict),
            ModelValue::Bits(a),
            ModelValue::Bits(b),
            ModelValue::Bits(c),
            ModelValue::Bits(d),
            rest @ ..,
        ] = answer.model.as_slice()
        else {
            return Err("invalid ranking observation model".into());
        };
        let values = labels
            .into_iter()
            .zip(rest)
            .map(|(name, v)| match v {
                ModelValue::Bool(b) => Ok((name, *b)),
                _ => Err("invalid Boolean history observation"),
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        Ok((
            answer.status,
            Some(
                json!({"strict":strict, "rank_pre":super::super::witness::digits(a,b),
            "rank_post":super::super::witness::digits(c,d),"values":values}),
            ),
        ))
    }
}
