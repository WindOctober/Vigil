//! Read-only proof bindings and local ranking diagnostics. Neither supplies
//! premises: every boundary value comes from the fixed product transition.
use super::*;
use crate::solver::ModelValue;
use serde_json::{Value, json};

type Cells = BTreeMap<String, (BoolTerm, BoolTerm)>;

pub(super) struct ProofHistories {
    pub reduction: Cells,
    pub cancellations: Cells,
    pub atoms: BTreeMap<String, BoolTerm>,
}

impl ProofHistories {
    pub fn bind(
        &self,
        model: &LoweredModel,
        source: &SourceContract,
        sys: &mut TransitionSystem,
        sample: &BoolTerm,
        initial: &mut BoolTerm,
        step: &mut BoolTerm,
    ) -> Result<(), String> {
        let design = &model.design.design;
        for obs in model.graph.observations() {
            if crate::verification::bind_clock_observation(sys, obs, initial, step)? {
                continue;
            }
            if obs.kind == "schedule_before" {
                let binding = crate::verification::schedule_binding(sys, obs)?;
                *step = sys.formula.and(step.clone(), binding);
                continue;
            }
            let f = &mut sys.formula;
            let (pre, post) = sys
                .observations
                .get(&obs.variable)
                .ok_or("missing observation")?;
            let (a, b) = if obs.kind == "local_var" {
                let &var_id = source
                    .rigid_locals
                    .iter()
                    .find(|&&id| design.variable(id).name == obs.target)
                    .ok_or_else(|| {
                        format!(
                            "invalid local_var '{}'; available: {:?}",
                            obs.target,
                            source
                                .rigid_locals
                                .iter()
                                .map(|&id| design.variable(id).name.as_str())
                                .collect::<Vec<_>>()
                        )
                    })?;
                let local = sys
                    .rigid_locals
                    .get(&var_id)
                    .ok_or_else(|| format!("missing rigid local '{}'", obs.target))?;
                let (l_width, l_signed, l_four) =
                    crate::symbolic::logic::shape(&design.variable(var_id).ty)
                        .map_err(|e| e.to_string())?;
                let (width, signed, four) =
                    crate::symbolic::logic::shape(&design.variable(obs.variable).ty)
                        .map_err(|e| e.to_string())?;
                if width != l_width || signed != l_signed || (l_four && !four) {
                    return Err(format!(
                        "local_var {} requires a {}-bit {} {} alias",
                        obs.target,
                        l_width,
                        if l_signed { "signed" } else { "unsigned" },
                        if l_four { "four-state" } else { "integral" }
                    ));
                }
                (local.clone(), local.clone())
            } else if obs.kind == "sampled_operand" {
                let ap = obs.target.split('.').next().unwrap_or_default();
                let bindings = source.sampled_operands(design, ap);
                let (_, operand, timing) = bindings.iter().find(|(name, ..)| name == &obs.target)
                    .ok_or_else(|| format!("invalid sampled_operand '{}'; available for {ap}: {:?}. Use a graph_histories binding from --describe-logic.",
                        obs.target, bindings.iter().map(|(name, ..)| name).collect::<Vec<_>>()))?;
                let clock = crate::environment::clock(design, *timing)?;
                let h = sys
                    .histories
                    .iter()
                    .find(|h| {
                        h.depth == 1
                            && h.gate.is_none()
                            && h.operands.contains(operand)
                            && (h.clock, h.edge) == clock
                    })
                    .ok_or("sampled operand has no bound RTL history")?;
                if h.ty.is_unpacked_storage() {
                    return Err(format!(
                        "sampled_operand {} cannot alias unpacked storage",
                        obs.target
                    ));
                }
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
                    "cancel_history" => self.cancellations.get(&obs.target),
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
        crate::verification::bind_ghosts(design, &model.graph, sys, Some(sample), initial, step)?;
        sys.observations_bound =
            model.graph.observations().len() + model.graph.ghosts().len() == sys.observations.len();
        Ok(())
    }

    pub fn rank_model_plan(
        &self,
        strict: &BoolTerm,
        components: &[probes::Field],
        rtl: &[probes::Field],
        event_atoms: &BTreeSet<String>,
    ) -> RankModelPlan {
        let mut terms = vec![strict.clone().into()];
        terms.extend(probes::terms(components, probes::BOTH));
        terms.extend(probes::terms(rtl, probes::BOTH));
        let large = self.reduction.len() + self.cancellations.len() > 8;
        let mut histories: Vec<_> = [
            ("history", &self.reduction),
            ("cancel_history", &self.cancellations),
        ]
        .into_iter()
        .flat_map(|(kind, cells)| cells.iter().map(move |(n, v)| (kind, n, v)))
        .filter(|(k, n, _)| !large || event_atoms.contains(*n) || *k == "cancel_history")
        .collect();
        if large {
            histories.sort_by_key(|(_, n, _)| !event_atoms.contains(*n));
            histories.truncate(6);
        }
        for (_, _, (a, b)) in &histories {
            terms.extend([a.clone().into(), b.clone().into()]);
        }
        let aps: Vec<_> = event_atoms
            .iter()
            .filter_map(|n| Some((n, self.atoms.get(n)?)))
            .take(6)
            .collect();
        terms.extend(aps.iter().map(|(_, v)| (*v).clone().into()));
        RankModelPlan {
            terms,
            components: components
                .iter()
                .map(|(name, ..)| name.to_string())
                .collect(),
            rtl: rtl.iter().map(|(name, ..)| name.to_string()).collect(),
            histories: histories
                .into_iter()
                .map(|(kind, name, _)| {
                    (
                        format!("{kind}.{name}"),
                        !large || event_atoms.contains(name),
                    )
                })
                .collect(),
            aps: aps.into_iter().map(|(name, _)| name.clone()).collect(),
        }
    }
}

/// The ordered projection and its report schema belong to the same trial.
/// No terms are asserted by requesting a diagnostic.
pub(super) struct RankModelPlan {
    pub terms: Vec<crate::symbolic::formula::Term>,
    components: Vec<String>,
    rtl: Vec<String>,
    histories: Vec<(String, bool)>,
    aps: Vec<String>,
}

impl RankModelPlan {
    pub fn decode_rank_model(
        &self,
        model: &[ModelValue],
        smt2: Option<&std::path::Path>,
    ) -> Result<Value, String> {
        if model.len() != self.terms.len() {
            return Err("incomplete ranking observation".into());
        }
        let [ModelValue::Bool(strict), fields @ ..] = model else {
            return Err("invalid ranking observation".into());
        };
        let mut rest = fields;
        let mut take_pair = || -> Result<(String, String), String> {
            let (v, tail) = rest.split_at(4);
            rest = tail;
            Ok((
                probes::read_bits(&v[..2]).ok_or("invalid pre value")?,
                probes::read_bits(&v[2..]).ok_or("invalid post value")?,
            ))
        };
        let mut ranks = Vec::new();
        let mut unknown_ranks = Vec::new();
        for name in &self.components {
            let (a, b) = take_pair()?;
            if probes::unknown(&a) || probes::unknown(&b) {
                unknown_ranks.push(name);
            }
            ranks.push(json!({"name":name,"pre":a,"post":b}));
        }
        let mut step = json!({"strict":strict,"rank_pre":ranks[0]["pre"],"rank_post":ranks[0]["post"],"values":{},"smt2":smt2});
        if ranks.len() > 1 {
            step["rank_components"] = ranks.into();
        }
        let fields = self
            .rtl
            .iter()
            .map(|n| {
                let (a, b) = take_pair()?;
                Ok((n.to_owned(), a, Some(b), true))
            })
            .collect::<Result<Vec<_>, String>>()?;
        probes::format_rtl_signals(&mut step, fields);
        for name in unknown_ranks {
            if step["unknown_signals"].is_null() {
                step["unknown_signals"] = json!([]);
            }
            step["unknown_signals"]
                .as_array_mut()
                .unwrap()
                .push(name.as_str().into());
        }
        for (name, always) in &self.histories {
            let [ModelValue::Bool(a), ModelValue::Bool(b), tail @ ..] = rest else {
                return Err("invalid history observation".into());
            };
            rest = tail;
            if *always || *a || *b {
                step["values"][format!("{name}.pre")] = (*a).into();
                step["values"][format!("{name}.post")] = (*b).into();
            }
        }
        for (name, v) in self.aps.iter().zip(rest) {
            let ModelValue::Bool(b) = v else {
                return Err("invalid AP observation".into());
            };
            step["values"][name] = (*b).into();
        }
        Ok(step)
    }
}
