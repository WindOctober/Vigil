//! Extraction of supported SVA into Spot PSL on one infinite trace per sampling event.
//! No response-pattern recognition or history synthesis occurs here. Unsupported
//! clocks and sequence forms fail explicitly, not approximately.
mod equality;
use super::cancellation::{self, Cancellation, CancellationEvent, Observations};
use super::ltl::{Binary as B, Ltl, Unary as U};
use super::sequence::{Binding, Run, Sequence};
use super::{ClockAssumption, Contract};
use crate::symbolic::formula::{BoolTerm, Formula};
use crate::symbolic::logic::Logic;
use crate::vir::*;
use equality::same_expr;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug)]
pub struct SourceContract {
    pub contract: Contract,
    pub timing: TimingId,
    /// Fixed host bindings; the candidate may reference these names, not rebind them.
    pub atoms: BTreeMap<String, ExprId>,
    pub starts: BTreeMap<String, PropertyId>,
    /// Rigid symbolic constants lowered from capture-once target property-local variables.
    pub rigid_locals: Vec<VariableId>,
    /// Exact 4-state equality guards (`cast(rhs, v.ty) === v`) for antecedent match items.
    pub local_guards: BTreeMap<String, (VariableId, ExprId)>,
    /// Goto gaps evaluate the SV expression `!b`, not `!is_true(b)`.
    false_atoms: BTreeSet<String>,
    pub cancellations: Vec<Cancellation>,
    pub target: PropertyId,
    pub cross_clock_domains: Vec<PremiseDomain>,
    pub cross_clock_step_assumptions: Vec<String>,
}

impl SourceContract {
    pub fn read(design: &Design, target: PropertyId) -> Result<Self, String> {
        Self::read_with_premises(design, target, &[])
    }

    /// Extract the source contract for `target` together with explicitly supplied
    /// already-certified temporal premises (never from untrusted certificates).
    pub fn read_with_premises(
        design: &Design,
        target: PropertyId,
        extra_premises: &[PropertyId],
    ) -> Result<Self, String> {
        let property = design.property(target);
        if property.kind != PropertyKind::Assert {
            return Err("logical target must be an RTL assertion".into());
        }
        let (timing, body) = envelope(design, property)?;
        let clock = crate::environment::clock(design, timing)?;
        let mut names = Names::default();
        let mut converter = Converter::new(design, &mut names);
        let mut domains = Vec::<(_, TimingId, Vec<_>)>::new();
        let target_formula = converter.assertion(property, body, true)?;
        let mut cross_clock_step_assumptions = Vec::new();
        let mut assumptions = Ltl::Constant(true);
        for property in design.properties() {
            if !property.actions.is_diagnostic_only(design) {
                return Err(format!(
                    "unsupported source assertion actions: {}",
                    property.display_label(design)
                ));
            }
            if matches!(property.kind, PropertyKind::Assume | PropertyKind::Restrict) {
                let (timing, body) = envelope(design, property)?;
                let key = crate::environment::clock(design, timing)?;
                if key != clock {
                    if crate::environment::is_step_sampled_assumption(design, property) {
                        cross_clock_step_assumptions.push(property.name.clone());
                        continue;
                    }
                    if let Some((_, _, properties)) = domains.iter_mut().find(|(k, ..)| *k == key) {
                        properties.push((property, body));
                    } else {
                        domains.push((key, timing, vec![(property, body)]));
                    }
                    continue;
                }
                assumptions = Ltl::binary(
                    B::And,
                    assumptions,
                    converter.assertion(property, body, false)?,
                );
            }
        }
        let mut seen_premises = BTreeSet::new();
        for &premise_id in extra_premises {
            if premise_id == target {
                return Err("temporal lemma cannot assume itself".into());
            }
            if !seen_premises.insert(premise_id) {
                return Err(format!(
                    "duplicate temporal premise: {}",
                    design.property(premise_id).name
                ));
            }
            let premise = design.property(premise_id);
            if premise.kind != PropertyKind::Assert {
                return Err(format!(
                    "{}: temporal lemma premise must be an assertion",
                    premise.name
                ));
            }
            let (timing, body) = envelope(design, premise)?;
            if crate::environment::clock(design, timing)? != clock {
                return Err(format!(
                    "{}: temporal lemma premise uses a different sampling clock",
                    premise.name
                ));
            }
            assumptions = Ltl::binary(
                B::And,
                assumptions,
                converter.assertion(premise, body, false)?,
            );
        }
        let Converter {
            atoms,
            starts,
            cancellations,
            rigid_locals,
            local_guards,
            false_atoms,
            ..
        } = converter;
        let mut cross_clock_domains = Vec::new();
        for (key, timing, properties) in domains {
            let mut conv = Converter::new(design, &mut names);
            let mut assumptions = Ltl::Constant(true);
            for (property, body) in properties {
                assumptions =
                    Ltl::binary(B::And, assumptions, conv.assertion(property, body, false)?);
            }
            cross_clock_domains.push(PremiseDomain {
                clock: clock_label(design, key)?,
                timing,
                assumptions,
                atoms: conv.atoms,
                starts: conv.starts,
                false_atoms: conv.false_atoms,
                cancellations: conv.cancellations,
            });
        }
        // Immediate input constraints remain in the RTL transition and initialization.
        Ok(Self {
            contract: Contract {
                clock_assumptions: cross_clock_domains
                    .iter()
                    .map(|d| ClockAssumption {
                        clock: d.clock.clone(),
                        assumptions: d.assumptions.clone(),
                    })
                    .collect(),
                target: target_formula,
                assumptions,
            },
            timing,
            cross_clock_domains,
            cross_clock_step_assumptions,
            atoms,
            starts,
            rigid_locals,
            local_guards,
            false_atoms,
            cancellations,
            target,
        })
    }

    pub fn describe(&self, design: &Design, files: &[String]) -> serde_json::Value {
        let cache: RefCell<HashMap<u32, Option<String>>> = RefCell::new(HashMap::new());
        let source = |id: ExprId| {
            design.expression(id).source.and_then(|span| {
                let path = files.get(span.file as usize)?;
                let mut cache = cache.borrow_mut();
                let text = cache
                    .entry(span.file)
                    .or_insert_with(|| std::fs::read_to_string(path).ok())
                    .as_deref()?;
                Some(serde_json::json!({
                    "file": path,
                    "start": span.start,
                    "end": span.end,
                    "text": text.get(span.start as usize..span.end as usize)
                }))
            })
        };
        let describe_atoms = |atoms: &BTreeMap<String, ExprId>, false_atoms: &BTreeSet<String>| {
            atoms.iter().map(|(name, id)| {
            let expr = design.expression(*id);
            let histories: Vec<_> = self.sampled_operands(design, name).into_iter().filter_map(|(alias, value, _)| {
                crate::symbolic::logic::shape(&design.expression(value).ty).ok().map(|(width, ..)|
                    serde_json::json!({"vig_observe":"sampled_operand","vig_of":alias,"width":width,"operand":source(value)}))
            }).collect();
            serde_json::json!({"name":name,"expression_id":id.0,"expression":format!("{:?}",expr.kind),"source":source(*id),
                "sampled_test":if false_atoms.contains(name) {"SV logical negation is definitely true"} else {"expression is definitely true"},
                "graph_history":if histories.len() == 1 { histories.first() } else { None },"graph_histories":histories})
        }).collect::<Vec<_>>()
        };
        let describe_starts = |starts: &BTreeMap<String, PropertyId>| {
            starts
                .iter()
                .map(|(ap, id)| {
                    serde_json::json!({
                        "name":ap, "directive":design.property(*id).name,
                        "meaning":"the clocked process reaches this directive on this sample"
                    })
                })
                .collect::<Vec<_>>()
        };
        let describe_cancel = |bindings: &[Cancellation]| {
            bindings.iter().map(|c| serde_json::json!({
                "condition_expression_id":c.condition.0,
                "condition":format!("{:?}", design.expression(c.condition).kind),
                "source":source(c.condition),
                "disabled_ap":c.disabled,"interrupted_ap":c.interrupted,
                "graph_history":c.interrupted.as_ref().map(|name| serde_json::json!({"vig_observe":"cancel_history","vig_of":name})),
                "disabled_semantics":"unsampled disable condition at current assertion evaluation",
                "interrupted_semantics":"cancellation since previous sample, including current disable; only affects attempts started earlier",
                "binding":"host-owned event observations; never free RTL inputs or agent assumptions"
            })).collect::<Vec<_>>()
        };
        let target_atoms = describe_atoms(&self.atoms, &self.false_atoms);
        let target_cancellations = describe_cancel(&self.cancellations);
        let cross_domains: Vec<_> = self
            .cross_clock_domains
            .iter()
            .map(|d| {
                let atoms = describe_atoms(&d.atoms, &d.false_atoms);
                let cancellations = describe_cancel(&d.cancellations);
                serde_json::json!({
                    "clock":d.clock, "original_temporal_assumptions":d.assumptions.to_string(),
                    "source_conjuncts":super::reduction::source_conjuncts(&d.assumptions).into_iter().map(ToString::to_string).collect::<Vec<_>>(),
                    "atoms":atoms,"procedural_starts":describe_starts(&d.starts),"cancellations":cancellations
                })
            })
            .collect();
        let local_guards: Vec<_> = self
            .local_guards
            .iter()
            .map(|(name, &(var_id, rhs))| {
                serde_json::json!({
                    "name": name,
                    "variable": design.variable(var_id).name,
                    "rhs_expression_id": rhs.0,
                    "rhs_source": source(rhs),
                    "meaning": "assigned RHS equals frozen symbolic property-local variable (4-state case equality)"
                })
            })
            .collect();
        serde_json::json!({
            "component":"logical_reduction", "property_proved":false,
            "target_name":design.property(self.target).name,
            "semantics":"infinite trace of the declared sampling event; RTL progress not established here",
            "clock":format!("{:?}",design.timing(self.timing).kind),
            "original_target":self.contract.target.to_string(),
            "cross_clock_step_assumptions":self.cross_clock_step_assumptions,
            "original_temporal_assumptions":self.contract.assumptions.to_string(),
            "source_conjuncts": {
                "target":super::reduction::source_conjuncts(&self.contract.target).into_iter().map(ToString::to_string).collect::<Vec<_>>(),
                "assumptions":super::reduction::source_conjuncts(&self.contract.assumptions).into_iter().map(ToString::to_string).collect::<Vec<_>>()
            },
            "atoms":target_atoms,
            "cross_clock_temporal_assumptions":cross_domains,
            "local_vars":self.rigid_locals.iter().filter_map(|&id| {
                let var = design.variable(id);
                crate::symbolic::logic::shape(&var.ty).ok().map(|(width, signed, four_state)| serde_json::json!({
                    "name": var.name,
                    "variable_id": id.0,
                    "width": width,
                    "signed": signed,
                    "four_state": four_state,
                    "vig_observe": "local_var",
                    "vig_of": var.name
                }))
            }).collect::<Vec<_>>(),
            "local_guards":local_guards,
            "procedural_starts":describe_starts(&self.starts), "cancellations":target_cancellations,
            "candidate_fields":{"clock_assumptions":"one {clock, histories?, assumptions, groups?} per cross_clock_temporal_assumptions entry", "histories":[{"name":"history_name","initial":false,"update":"Boolean expression over current AP and histories"}],
                "target":"Boolean combination of GF/FG state predicates", "assumptions":"Boolean combination of GF/FG state predicates"}
        })
    }

    /// Stage 1 works on the fixed propositional alphabet, not its RTL bindings.
    pub fn describe_for_agent(&self, design: &Design) -> serde_json::Value {
        let compact_cancels = |bindings: &[Cancellation]| {
            bindings
                .iter()
                .map(|c| {
                    let mut entry = serde_json::Map::new();
                    entry.insert("disabled_ap".into(), c.disabled.clone().into());
                    if let Some(int) = &c.interrupted {
                        entry.insert("interrupted_ap".into(), int.clone().into());
                    }
                    serde_json::Value::Object(entry)
                })
                .collect::<Vec<_>>()
        };
        let compact_starts = |starts: &BTreeMap<String, PropertyId>| {
            starts
                .iter()
                .map(|(ap, id)| serde_json::json!({"name": ap, "directive": design.property(*id).name}))
                .collect::<Vec<_>>()
        };
        let mut out = serde_json::Map::new();
        out.insert(
            "target_name".into(),
            design.property(self.target).name.clone().into(),
        );
        out.insert(
            "source_conjuncts".into(),
            serde_json::json!({
                "target": super::reduction::source_conjuncts(&self.contract.target).into_iter().map(ToString::to_string).collect::<Vec<_>>(),
                "assumptions": super::reduction::source_conjuncts(&self.contract.assumptions).into_iter().map(ToString::to_string).collect::<Vec<_>>()
            }),
        );
        let cancels = compact_cancels(&self.cancellations);
        if !cancels.is_empty() {
            out.insert("cancellations".into(), cancels.into());
        }
        let starts = compact_starts(&self.starts);
        if !starts.is_empty() {
            out.insert("procedural_starts".into(), starts.into());
        }
        if !self.cross_clock_domains.is_empty() {
            let domains: Vec<_> = self
                .cross_clock_domains
                .iter()
                .map(|d| {
                    let mut dom = serde_json::Map::new();
                    dom.insert("clock".into(), d.clock.clone().into());
                    dom.insert(
                        "source_conjuncts".into(),
                        super::reduction::source_conjuncts(&d.assumptions)
                            .into_iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .into(),
                    );
                    let c = compact_cancels(&d.cancellations);
                    if !c.is_empty() {
                        dom.insert("cancellations".into(), c.into());
                    }
                    let s = compact_starts(&d.starts);
                    if !s.is_empty() {
                        dom.insert("procedural_starts".into(), s.into());
                    }
                    serde_json::Value::Object(dom)
                })
                .collect();
            out.insert("cross_clock_temporal_assumptions".into(), domains.into());
        }
        serde_json::Value::Object(out)
    }

    /// Compact Stage 2 binding table covering target and cross-clock domains.
    pub fn describe_bindings(
        &self,
        design: &Design,
        files: &[String],
        clock_observations: &serde_json::Value,
    ) -> serde_json::Value {
        self.bindings_with_snapshot(design, files, clock_observations, None)
    }

    pub(crate) fn bindings_with_snapshot(
        &self,
        design: &Design,
        files: &[String],
        clock_observations: &serde_json::Value,
        snapshot: Option<(u32, &str)>,
    ) -> serde_json::Value {
        let cache: RefCell<HashMap<u32, Option<String>>> = RefCell::new(HashMap::new());
        let snippet = |id: ExprId| -> Option<String> {
            let span = design.expression(id).source?;
            if let Some((file, text)) = snapshot
                && span.file == file
            {
                return text
                    .get(span.start as usize..span.end as usize)
                    .map(str::to_owned);
            }
            let path = files.get(span.file as usize)?;
            let mut cache = cache.borrow_mut();
            let text = cache
                .entry(span.file)
                .or_insert_with(|| std::fs::read_to_string(path).ok())
                .as_deref()?;
            text.get(span.start as usize..span.end as usize)
                .map(str::to_owned)
        };
        let bind_atoms = |atoms: &BTreeMap<String, ExprId>, false_atoms: &BTreeSet<String>| {
            atoms
                .iter()
                .map(|(name, id)| {
                    let mut entry = serde_json::Map::new();
                    entry.insert("name".into(), name.clone().into());
                    if let Some(text) = snippet(*id) {
                        entry.insert("text".into(), text.into());
                    }
                    if false_atoms.contains(name) {
                        entry.insert("negated".into(), true.into());
                    }
                    let histories: Vec<_> = self
                        .sampled_operands(design, name)
                        .into_iter()
                        .filter_map(|(alias, value, _)| {
                            crate::symbolic::logic::shape(&design.expression(value).ty)
                                .ok()
                                .map(|(width, ..)| {
                                    serde_json::json!({
                                        "vig_of": alias,
                                        "width": width,
                                        "operand": snippet(value)
                                    })
                                })
                        })
                        .collect();
                    if !histories.is_empty() {
                        entry.insert("graph_histories".into(), histories.into());
                    }
                    serde_json::Value::Object(entry)
                })
                .collect::<Vec<_>>()
        };
        let bind_cancels = |bindings: &[Cancellation]| {
            let mut sorted: Vec<_> = bindings.iter().collect();
            sorted.sort_by_key(|c| &c.disabled);
            sorted
                .into_iter()
                .map(|c| {
                    let mut entry = serde_json::Map::new();
                    entry.insert("disabled_ap".into(), c.disabled.clone().into());
                    if let Some(int) = &c.interrupted {
                        entry.insert("interrupted_ap".into(), int.clone().into());
                        entry.insert(
                            "graph_history".into(),
                            serde_json::json!({"vig_observe": "cancel_history", "vig_of": int}),
                        );
                    }
                    if let Some(text) = snippet(c.condition) {
                        entry.insert("text".into(), text.into());
                    }
                    serde_json::Value::Object(entry)
                })
                .collect::<Vec<_>>()
        };
        let mut out = serde_json::Map::new();
        out.insert(
            "atoms".into(),
            bind_atoms(&self.atoms, &self.false_atoms).into(),
        );
        let cancels = bind_cancels(&self.cancellations);
        if !cancels.is_empty() {
            out.insert("cancellations".into(), cancels.into());
        }
        if !self.starts.is_empty() {
            let starts: Vec<_> = self
                .starts
                .iter()
                .map(|(ap, id)| serde_json::json!({"name": ap, "directive": design.property(*id).name}))
                .collect();
            out.insert("procedural_starts".into(), starts.into());
        }
        if !self.cross_clock_domains.is_empty() {
            let domains: Vec<_> = self
                .cross_clock_domains
                .iter()
                .map(|d| {
                    let mut dom = serde_json::Map::new();
                    dom.insert("clock".into(), d.clock.clone().into());
                    dom.insert("atoms".into(), bind_atoms(&d.atoms, &d.false_atoms).into());
                    let c = bind_cancels(&d.cancellations);
                    if !c.is_empty() {
                        dom.insert("cancellations".into(), c.into());
                    }
                    if !d.starts.is_empty() {
                        let s: Vec<_> = d
                            .starts
                            .iter()
                            .map(|(ap, id)| serde_json::json!({"name": ap, "directive": design.property(*id).name}))
                            .collect();
                        dom.insert("procedural_starts".into(), s.into());
                    }
                    serde_json::Value::Object(dom)
                })
                .collect();
            out.insert("cross_clock_domains".into(), domains.into());
        }
        if !self.rigid_locals.is_empty() {
            let vars: Vec<_> = self
                .rigid_locals
                .iter()
                .filter_map(|&id| {
                    let var = design.variable(id);
                    crate::symbolic::logic::shape(&var.ty).ok().map(
                        |(width, signed, four_state)| {
                            serde_json::json!({
                                "name": var.name,
                                "width": width,
                                "signed": signed,
                                "four_state": four_state,
                                "vig_observe": "local_var",
                                "vig_of": var.name
                            })
                        },
                    )
                })
                .collect();
            out.insert("local_vars".into(), vars.into());
        }
        if !self.local_guards.is_empty() {
            let guards: Vec<_> = self
                .local_guards
                .iter()
                .map(|(name, &(var_id, rhs))| {
                    serde_json::json!({
                        "name": name,
                        "variable": design.variable(var_id).name,
                        "rhs": snippet(rhs)
                    })
                })
                .collect();
            out.insert("local_guards".into(), guards.into());
        }
        if clock_observations
            .as_array()
            .is_some_and(|items| !items.is_empty())
        {
            out.insert("clock_observations".into(), clock_observations.clone());
        }
        serde_json::Value::Object(out)
    }

    /// Discover value-change cells in scalar compositions without changing the AP
    /// or synthesizing state. Names follow operand order, not arena allocation.
    pub(crate) fn sampled_operands(
        &self,
        design: &Design,
        ap: &str,
    ) -> Vec<(String, ExprId, TimingId)> {
        let Some(&root) = self.atoms.get(ap).or_else(|| {
            self.cross_clock_domains
                .iter()
                .find_map(|d| d.atoms.get(ap))
        }) else {
            return Vec::new();
        };
        let mut pending = vec![root];
        let mut visited = std::collections::BTreeSet::new();
        let mut cells = Vec::new();
        while let Some(id) = pending.pop() {
            if !visited.insert(id) {
                continue;
            }
            match &design.expression(id).kind {
                ExprKind::SampledValue(SampledValueExpr::ValueChange {
                    value,
                    clock: SamplingClock::Resolved(timing),
                    ..
                }) => {
                    cells.push((*value, *timing));
                }
                ExprKind::Unary { operand, .. }
                | ExprKind::Cast { value: operand, .. }
                | ExprKind::IntegralCall {
                    argument: operand, ..
                } => pending.push(*operand),
                ExprKind::Binary { left, right, .. } => pending.extend([*right, *left]),
                ExprKind::EnumStep {
                    receiver, count, ..
                } => {
                    pending.extend(count);
                    pending.push(*receiver);
                }
                ExprKind::Inside { value, items } => {
                    pending.extend(items.iter().flat_map(|item| item.operands()).rev());
                    pending.push(*value);
                }
                ExprKind::Ternary {
                    condition,
                    when_true,
                    when_false,
                } => pending.extend([*when_false, *when_true, *condition]),
                _ => {}
            }
        }
        let single = cells.len() == 1;
        cells
            .into_iter()
            .enumerate()
            .map(|(i, (value, timing))| {
                (
                    if single {
                        ap.to_owned()
                    } else {
                        format!("{ap}.{i}")
                    },
                    value,
                    timing,
                )
            })
            .collect()
    }

    /// Bind one execution observation to the sample-word interface. The caller
    /// must cover all cancellation events, not merely compare sampled reset
    /// levels. `values` are definite-satisfaction values sampled before RTL
    /// updates. Feed the resulting APs to CheckedReduction::extend on `sample`.
    pub fn observe(
        &self,
        f: &mut Formula,
        sample: BoolTerm,
        values: &BTreeMap<ExprId, Logic>,
        events: &BTreeMap<ExprId, CancellationEvent>,
    ) -> Result<Observations, String> {
        if !self.local_guards.is_empty() {
            return Err(
                "property local variable guards require observe_step with rigid locals".into(),
            );
        }
        self.observe_step(
            f,
            sample,
            values,
            events,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn observe_step(
        &self,
        f: &mut Formula,
        sample: BoolTerm,
        values: &BTreeMap<ExprId, Logic>,
        events: &BTreeMap<ExprId, CancellationEvent>,
        starts: &BTreeMap<PropertyId, BoolTerm>,
        rigid_locals: &BTreeMap<VariableId, Logic>,
        local_types: &BTreeMap<VariableId, VirType>,
    ) -> Result<Observations, String> {
        let atoms = self.sampled_atoms(f, values, starts, rigid_locals, local_types)?;
        cancellation::observe(&self.cancellations, f, sample, events, atoms)
    }

    pub(crate) fn sampled_atoms(
        &self,
        f: &mut Formula,
        values: &BTreeMap<ExprId, Logic>,
        starts: &BTreeMap<PropertyId, BoolTerm>,
        rigid_locals: &BTreeMap<VariableId, Logic>,
        local_types: &BTreeMap<VariableId, VirType>,
    ) -> Result<BTreeMap<String, BoolTerm>, String> {
        let mut result = bind_atoms(
            &self.atoms,
            &self.false_atoms,
            &self.starts,
            f,
            values,
            starts,
        )?;
        for (name, &(var_id, rhs)) in &self.local_guards {
            let rhs_val = values
                .get(&rhs)
                .cloned()
                .ok_or_else(|| format!("missing local-var capture RHS expression {}", rhs.0))?;
            let ty = local_types
                .get(&var_id)
                .ok_or_else(|| format!("missing local-var type for variable {}", var_id.0))?;
            let coerced = f.cast_logic(rhs_val, ty).map_err(|e| e.to_string())?;
            let local = rigid_locals
                .get(&var_id)
                .cloned()
                .ok_or_else(|| format!("missing rigid symbolic local variable {}", var_id.0))?;
            result.insert(name.clone(), f.same_value(coerced, local));
        }
        Ok(result)
    }
}

#[derive(Debug)]
pub struct PremiseDomain {
    pub clock: String,
    pub timing: TimingId,
    pub assumptions: Ltl,
    pub atoms: BTreeMap<String, ExprId>,
    pub starts: BTreeMap<String, PropertyId>,
    false_atoms: BTreeSet<String>,
    pub cancellations: Vec<Cancellation>,
}

fn clock_label(design: &Design, (signal, edge): (SignalId, EdgeKind)) -> Result<String, String> {
    let edge = match edge {
        EdgeKind::PosEdge => "posedge",
        EdgeKind::NegEdge => "negedge",
        _ => return Err("unsupported clock edge".into()),
    };
    Ok(format!("{edge} {}", design.signal(signal).name))
}

impl PremiseDomain {
    pub fn observe_step(
        &self,
        f: &mut Formula,
        sample: BoolTerm,
        values: &BTreeMap<ExprId, Logic>,
        events: &BTreeMap<ExprId, CancellationEvent>,
        starts: &BTreeMap<PropertyId, BoolTerm>,
    ) -> Result<Observations, String> {
        let atoms = bind_atoms(
            &self.atoms,
            &self.false_atoms,
            &self.starts,
            f,
            values,
            starts,
        )?;
        cancellation::observe(&self.cancellations, f, sample, events, atoms)
    }
}

fn bind_atoms(
    atoms: &BTreeMap<String, ExprId>,
    false_atoms: &BTreeSet<String>,
    directives: &BTreeMap<String, PropertyId>,
    f: &mut Formula,
    values: &BTreeMap<ExprId, Logic>,
    starts: &BTreeMap<PropertyId, BoolTerm>,
) -> Result<BTreeMap<String, BoolTerm>, String> {
    let mut result = atoms
        .iter()
        .map(|(name, id)| {
            let mut v = values
                .get(id)
                .cloned()
                .ok_or_else(|| format!("missing sampled expression {}", id.0))?;
            if false_atoms.contains(name) {
                v = f.unary_logic(UnaryOp::Not, v).map_err(|e| e.to_string())?;
            }
            Ok::<_, String>((name.clone(), f.is_true(v)))
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    for (name, id) in directives {
        result.insert(
            name.clone(),
            starts
                .get(id)
                .ok_or("missing procedural assertion start")?
                .clone(),
        );
    }
    Ok(result)
}

fn envelope(design: &Design, property: &Property) -> Result<(TimingId, TemporalId), String> {
    if !property.actions.is_diagnostic_only(design) {
        return Err(format!(
            "{}: assertion actions are not a propositional LTL formula",
            property.display_label(design)
        ));
    }
    match design.temporal(property.expression).kind {
        TemporalExprKind::Clocking { timing, expression } => Ok((timing, expression)),
        _ => Err(format!(
            "{}: expected an outer sampling clock",
            property.display_label(design)
        )),
    }
}

#[derive(Default)]
struct Names {
    next_atom: usize,
    next_cancel: usize,
    next_start: usize,
}
fn take(counter: &mut usize) -> usize {
    let n = *counter;
    *counter += 1;
    n
}
struct Converter<'a> {
    names: &'a mut Names,
    design: &'a Design,
    atoms: BTreeMap<String, ExprId>,
    starts: BTreeMap<String, PropertyId>,
    false_atoms: BTreeSet<String>,
    cancellations: Vec<Cancellation>,
    allow_locals: bool,
    active_locals: BTreeSet<VariableId>,
    assigned_locals: BTreeSet<VariableId>,
    ever_assigned: BTreeSet<VariableId>,
    seen_local_names: BTreeSet<String>,
    rigid_locals: Vec<VariableId>,
    local_guards: BTreeMap<String, (VariableId, ExprId)>,
}

impl<'a> Converter<'a> {
    fn new(design: &'a Design, names: &'a mut Names) -> Self {
        Self {
            names,
            design,
            atoms: BTreeMap::new(),
            false_atoms: BTreeSet::new(),
            cancellations: Vec::new(),
            starts: BTreeMap::new(),
            allow_locals: true,
            active_locals: BTreeSet::new(),
            assigned_locals: BTreeSet::new(),
            ever_assigned: BTreeSet::new(),
            seen_local_names: BTreeSet::new(),
            rigid_locals: Vec::new(),
            local_guards: BTreeMap::new(),
        }
    }

    fn assertion(
        &mut self,
        property: &Property,
        body: TemporalId,
        allow_locals: bool,
    ) -> Result<Ltl, String> {
        let prev = self.allow_locals;
        self.allow_locals = allow_locals;
        let result = (|| {
            let converted = if let TemporalExprKind::DisableIff {
                condition,
                expression,
            } = self.design.temporal(body).kind
            {
                self.check_expr_locals(condition, false)?;
                let value = self.convert(expression)?;
                let binding = if let Some(c) = self
                    .cancellations
                    .iter_mut()
                    .find(|c| same_expr(self.design, c.condition, condition))
                {
                    if !value.is_state() && c.interrupted.is_none() {
                        c.interrupted = Some(c.disabled.replace("_now", "_since"));
                    }
                    c.clone()
                } else {
                    let i = take(&mut self.names.next_cancel);
                    let c = Cancellation {
                        condition,
                        disabled: format!("cancel{i}_now"),
                        interrupted: (!value.is_state()).then(|| format!("cancel{i}_since")),
                    };
                    self.cancellations.push(c.clone());
                    c
                };
                cancellation::compile(&value, &binding)?
            } else {
                self.convert(body)?
            };
            let attempt = if property.procedural {
                let name = format!("start{}", take(&mut self.names.next_start));
                self.starts.insert(name.clone(), property.id);
                Ltl::Atom(name).implies(converted)
            } else {
                converted
            };
            Ok(Ltl::unary(U::Always, attempt))
        })();
        self.allow_locals = prev;
        result
    }

    fn atom(&mut self, expression: ExprId) -> Result<Ltl, String> {
        self.sample_test(expression, false)
    }

    fn sample_test(&mut self, expression: ExprId, negated: bool) -> Result<Ltl, String> {
        self.check_expr_locals(expression, true)?;
        let name = self
            .atoms
            .iter()
            .find_map(|(name, id)| {
                (same_expr(self.design, *id, expression)
                    && self.false_atoms.contains(name) == negated)
                    .then(|| name.clone())
            })
            .unwrap_or_else(|| format!("ap{}", take(&mut self.names.next_atom)));
        self.atoms.entry(name.clone()).or_insert(expression);
        if negated {
            self.false_atoms.insert(name.clone());
        }
        Ok(Ltl::Atom(name))
    }

    fn check_expr_locals(&self, id: ExprId, allow_assigned: bool) -> Result<(), String> {
        let mut stack = vec![id];
        let mut visited = BTreeSet::new();
        while let Some(expr_id) = stack.pop() {
            if !visited.insert(expr_id) {
                continue;
            }
            match &self.design.expression(expr_id).kind {
                ExprKind::Variable(v) if self.active_locals.contains(v) => {
                    if !allow_assigned || !self.assigned_locals.contains(v) {
                        return Err(format!(
                            "property local variable '{}' read before assignment or outside implication scope",
                            self.design.variable(*v).name
                        ));
                    }
                }
                ExprKind::Urandom => return Err("$urandom in assertion predicate".into()),
                ExprKind::Assignment(_) | ExprKind::Update { .. } => {
                    return Err("unsupported side-effect expression in assertion predicate".into());
                }
                ExprKind::SampledValue(sampled) => {
                    let inner: Vec<ExprId> = match sampled {
                        SampledValueExpr::Sampled { value }
                        | SampledValueExpr::ValueChange { value, .. } => vec![*value],
                        SampledValueExpr::Past {
                            value, ticks, gate, ..
                        } => std::iter::once(*value)
                            .chain(ticks.iter().copied())
                            .chain(gate.iter().copied())
                            .collect(),
                    };
                    for sub in inner {
                        stack.push(sub);
                        if self.expr_mentions_any_local(sub) {
                            return Err(
                                "sampled value function on property local variable is unsupported"
                                    .into(),
                            );
                        }
                    }
                }
                ExprKind::Call { arguments, .. } => {
                    for arg in arguments {
                        match arg {
                            CallArgument::Input(value) => stack.push(*value),
                            CallArgument::Output(Some(_))
                            | CallArgument::InOut(_)
                            | CallArgument::Ref(_)
                            | CallArgument::ConstRef(_) => {
                                return Err(
                                    "unsupported non-input call argument in assertion predicate"
                                        .into(),
                                );
                            }
                            CallArgument::Output(None) => {}
                        }
                    }
                }
                ExprKind::Cast {
                    is_const_cast: true,
                    ..
                } => {
                    return Err(
                        "const' current-value capture is unsupported in concurrent assertions"
                            .into(),
                    );
                }
                ExprKind::Unary { operand, .. }
                | ExprKind::Member { value: operand, .. }
                | ExprKind::Cast { value: operand, .. }
                | ExprKind::IntegralCall {
                    argument: operand, ..
                } => stack.push(*operand),
                ExprKind::Binary { left, right, .. }
                | ExprKind::ElementSelect {
                    value: left,
                    index: right,
                }
                | ExprKind::Replication {
                    count: left,
                    value: right,
                } => stack.extend([*left, *right]),
                ExprKind::Ternary {
                    condition,
                    when_true,
                    when_false,
                } => stack.extend([*condition, *when_true, *when_false]),
                ExprKind::RangeSelect { value, selection } => {
                    stack.extend([*value, selection.left, selection.right]);
                }
                ExprKind::Concat(values)
                | ExprKind::AssignmentPattern(values)
                | ExprKind::ArrayConstant(values)
                | ExprKind::DiagnosticCall {
                    arguments: values, ..
                } => stack.extend(values.iter().copied()),
                ExprKind::StreamingConcat(stream) => {
                    for element in &stream.streams {
                        stack.push(element.operand);
                        if let Some(with) = &element.with {
                            match with {
                                StreamRange::Index(idx) => stack.push(*idx),
                                StreamRange::Range(r) => stack.extend([r.left, r.right]),
                            }
                        }
                    }
                }
                ExprKind::Inside { value, items } => {
                    stack.push(*value);
                    stack.extend(items.iter().flat_map(|item| item.operands()));
                }
                ExprKind::EnumStep {
                    receiver, count, ..
                } => {
                    stack.push(*receiver);
                    if let Some(c) = count {
                        stack.push(*c);
                    }
                }
                ExprKind::Time { .. }
                | ExprKind::LValueReference
                | ExprKind::Constant(_)
                | ExprKind::StringConstant(_)
                | ExprKind::Signal(_)
                | ExprKind::Variable(_) => {}
            }
        }
        Ok(())
    }

    fn expr_mentions_any_local(&self, id: ExprId) -> bool {
        if self.active_locals.is_empty() {
            return false;
        }
        let mut stack = vec![id];
        let mut visited = BTreeSet::new();
        while let Some(expr_id) = stack.pop() {
            if !visited.insert(expr_id) {
                continue;
            }
            match &self.design.expression(expr_id).kind {
                ExprKind::Variable(v) if self.active_locals.contains(v) => return true,
                ExprKind::Unary { operand, .. }
                | ExprKind::Member { value: operand, .. }
                | ExprKind::Cast { value: operand, .. }
                | ExprKind::IntegralCall {
                    argument: operand, ..
                } => stack.push(*operand),
                ExprKind::Binary { left, right, .. }
                | ExprKind::ElementSelect {
                    value: left,
                    index: right,
                }
                | ExprKind::Replication {
                    count: left,
                    value: right,
                } => stack.extend([*left, *right]),
                ExprKind::Ternary {
                    condition,
                    when_true,
                    when_false,
                } => stack.extend([*condition, *when_true, *when_false]),
                ExprKind::RangeSelect { value, selection } => {
                    stack.extend([*value, selection.left, selection.right]);
                }
                ExprKind::Concat(values)
                | ExprKind::AssignmentPattern(values)
                | ExprKind::ArrayConstant(values)
                | ExprKind::DiagnosticCall {
                    arguments: values, ..
                } => stack.extend(values.iter().copied()),
                ExprKind::StreamingConcat(stream) => {
                    for element in &stream.streams {
                        stack.push(element.operand);
                        if let Some(with) = &element.with {
                            match with {
                                StreamRange::Index(idx) => stack.push(*idx),
                                StreamRange::Range(r) => stack.extend([r.left, r.right]),
                            }
                        }
                    }
                }
                ExprKind::Inside { value, items } => {
                    stack.push(*value);
                    stack.extend(items.iter().flat_map(|item| item.operands()));
                }
                ExprKind::EnumStep {
                    receiver, count, ..
                } => {
                    stack.push(*receiver);
                    if let Some(c) = count {
                        stack.push(*c);
                    }
                }
                ExprKind::Call { arguments, .. } => {
                    for arg in arguments {
                        if let CallArgument::Input(value) = arg {
                            stack.push(*value);
                        }
                    }
                }
                ExprKind::SampledValue(sampled) => match sampled {
                    SampledValueExpr::Sampled { value }
                    | SampledValueExpr::ValueChange { value, .. } => stack.push(*value),
                    SampledValueExpr::Past {
                        value, ticks, gate, ..
                    } => {
                        stack.push(*value);
                        stack.extend(ticks.iter().copied());
                        stack.extend(gate.iter().copied());
                    }
                },
                ExprKind::Assignment(a) => stack.push(a.value),
                ExprKind::Urandom
                | ExprKind::Update { .. }
                | ExprKind::Time { .. }
                | ExprKind::LValueReference
                | ExprKind::Constant(_)
                | ExprKind::StringConstant(_)
                | ExprKind::Signal(_)
                | ExprKind::Variable(_) => {}
            }
        }
        false
    }

    fn convert(&mut self, id: TemporalId) -> Result<Ltl, String> {
        use BinaryTemporalOp as TB;
        use UnaryTemporalOp as TU;
        let node = self.design.temporal(id);
        Ok(match &node.kind {
            TemporalExprKind::LocalScope { locals, body } => {
                if !self.allow_locals {
                    return Err(
                        "property local variables are only supported in universal positions of the target assertion"
                            .into(),
                    );
                }
                for &var_id in locals {
                    let var = self.design.variable(var_id);
                    if var.initializer.is_some() {
                        return Err(format!(
                            "initialized property local variable '{}' is unsupported",
                            var.name
                        ));
                    }
                    crate::symbolic::logic::shape(&var.ty).map_err(|e| {
                        format!("unsupported property local variable '{}': {e}", var.name)
                    })?;
                    if !self.seen_local_names.insert(var.name.clone()) {
                        return Err(format!(
                            "duplicate property local variable name '{}'",
                            var.name
                        ));
                    }
                    self.active_locals.insert(var_id);
                    self.rigid_locals.push(var_id);
                }
                let converted = self.convert(*body)?;
                for &var_id in locals {
                    if !self.ever_assigned.contains(&var_id) {
                        return Err(format!(
                            "unassigned property local variable '{}'",
                            self.design.variable(var_id).name
                        ));
                    }
                    self.active_locals.remove(&var_id);
                    self.assigned_locals.remove(&var_id);
                }
                converted
            }
            TemporalExprKind::Simple {
                expression,
                repetition: None,
            } => self.atom(*expression)?,
            TemporalExprKind::Unary { op, operand, range } => {
                let prev = self.allow_locals;
                if !matches!(op, TU::Always | TU::SAlways | TU::NextTime | TU::SNextTime) {
                    self.allow_locals = false;
                }
                let value = self.convert(*operand);
                self.allow_locals = prev;
                let value = value?;
                match op {
                    TU::Not if range.is_none() => value.negated(),
                    TU::NextTime | TU::SNextTime => {
                        let count = match range {
                            None => 1,
                            Some(r) if r.max() == Some(r.min()) => r.min(),
                            _ => return Err("nexttime needs an exact finite offset".into()),
                        };
                        shift(value, count)?
                    }
                    TU::Always | TU::SEventually if range.is_none_or(|r| r.max().is_none()) => {
                        let op = if *op == TU::Always {
                            U::Always
                        } else {
                            U::Eventually
                        };
                        shift(Ltl::unary(op, value), range.map_or(0, |r| r.min()))?
                    }
                    // Finite bounded quantification has no unresolved end-of-word
                    // distinction on the infinite trace used by this adapter.
                    TU::Always | TU::SAlways | TU::Eventually | TU::SEventually
                        if range.is_some_and(|r| r.max().is_some()) =>
                    {
                        let r = range.unwrap();
                        let op = if matches!(op, TU::Always | TU::SAlways) {
                            B::And
                        } else {
                            B::Or
                        };
                        if r.max().unwrap() > 256 {
                            return Err(
                                "bounded temporal expansion exceeds 256; supply a future adapter"
                                    .into(),
                            );
                        }
                        (r.min()..=r.max().unwrap())
                            .map(|n| shift(value.clone(), n))
                            .collect::<Result<Vec<_>, _>>()?
                            .into_iter()
                            .reduce(|a, b| Ltl::binary(op, a, b))
                            .unwrap()
                    }
                    _ => {
                        return Err(format!(
                            "unsupported SVA unary operator/range at {}: {:?}",
                            id.0, node.kind
                        ));
                    }
                }
            }
            TemporalExprKind::Binary { op, left, right } => {
                if matches!(op, TB::OverlappedImplication | TB::NonOverlappedImplication)
                    && !matches!(
                        self.design.temporal(*left).kind,
                        TemporalExprKind::Simple {
                            repetition: None,
                            ..
                        }
                    )
                {
                    let assigned_before = self.assigned_locals.clone();
                    let allow_assign = self.allow_locals && !self.active_locals.is_empty();
                    let result = (|| {
                        let runs = self.runs(*left, allow_assign)?;
                        let mut tail = self.convert(*right)?;
                        if *op == TB::NonOverlappedImplication {
                            tail = Ltl::unary(U::Next, tail);
                        }
                        self.bind(runs, Binding::Suffix(tail))
                    })();
                    self.assigned_locals = assigned_before;
                    return result;
                }
                if *op == TB::Throughout {
                    return self.sequence(id, Strength::Weak);
                }
                if node.category == TemporalCategory::Sequence
                    && !matches!(
                        (
                            &self.design.temporal(*left).kind,
                            &self.design.temporal(*right).kind
                        ),
                        (
                            TemporalExprKind::Simple {
                                repetition: None,
                                ..
                            },
                            TemporalExprKind::Simple {
                                repetition: None,
                                ..
                            }
                        )
                    )
                {
                    return Err("compound sequence requires an endpoint-aware adapter".into());
                }
                let prev = self.allow_locals;
                let left_universal = matches!(op, TB::And);
                let right_universal = matches!(
                    op,
                    TB::And
                        | TB::Implies
                        | TB::OverlappedImplication
                        | TB::NonOverlappedImplication
                );
                self.allow_locals = prev && left_universal;
                let a = self.convert(*left);
                self.allow_locals = prev && right_universal;
                let b = a.and_then(|a| Ok((a, self.convert(*right)?)));
                self.allow_locals = prev;
                let (a, b) = b?;
                match op {
                    TB::And => Ltl::binary(B::And, a, b),
                    TB::Or => Ltl::binary(B::Or, a, b),
                    TB::Implies | TB::OverlappedImplication => a.implies(b),
                    TB::NonOverlappedImplication => a.implies(Ltl::unary(U::Next, b)),
                    TB::Iff => a.equivalent(b),
                    TB::SUntil | TB::Until | TB::SUntilWith | TB::UntilWith => {
                        let end = if matches!(op, TB::SUntilWith | TB::UntilWith) {
                            Ltl::binary(B::And, a.clone(), b)
                        } else {
                            b
                        };
                        let strong = Ltl::binary(B::Until, a.clone(), end);
                        if matches!(op, TB::Until | TB::UntilWith) {
                            Ltl::binary(B::Or, strong, Ltl::unary(U::Always, a))
                        } else {
                            strong
                        }
                    }
                    _ => return Err(format!("unsupported SVA binary operator: {op:?}")),
                }
            }
            TemporalExprKind::SequenceConcat(_)
            | TemporalExprKind::SequenceWithMatch { .. }
            | TemporalExprKind::Simple {
                repetition: Some(_),
                ..
            } => self.sequence(id, Strength::Weak)?,
            TemporalExprKind::StrongWeak { sequence, strength } => {
                self.sequence(*sequence, *strength)?
            }
            _ => {
                return Err(format!(
                    "unsupported SVA envelope or sequence at {}: {:?}; not silently removed",
                    id.0, node.kind
                ));
            }
        })
    }

    fn sequence(&mut self, id: TemporalId, strength: Strength) -> Result<Ltl, String> {
        let runs = self.runs(id, false)?;
        self.bind(
            runs,
            match strength {
                Strength::Strong => Binding::Strong,
                Strength::Weak => Binding::Weak,
            },
        )
    }

    fn bind(&self, runs: Vec<Run>, binding: Binding) -> Result<Ltl, String> {
        if runs.iter().all(|r| r.min == 0) {
            return Err(
                "nullable sequence at a property or implication boundary is unsupported".into(),
            );
        }
        Ok(Ltl::Sequence(Box::new(Sequence {
            runs,
            binding,
            interrupt: None,
        })))
    }

    /// Linear SERE fragment. Delay counts are endpoint distances: after a
    /// nonempty left operand ##1 consumes no intervening letter. At the start
    /// there is no operand, so ##1 skips precisely one sample.
    fn runs(&mut self, id: TemporalId, allow_match_assign: bool) -> Result<Vec<Run>, String> {
        use TemporalExprKind as T;
        match &self.design.temporal(id).kind {
            T::Simple {
                expression,
                repetition,
            } => {
                let value = self.atom(*expression)?;
                let Some(rep) = repetition else {
                    return Ok(vec![Run::new(value, 1, Some(1))?]);
                };
                match rep.kind {
                    RepetitionKind::Consecutive => {
                        Ok(vec![Run::new(value, rep.range.min(), rep.range.max())?])
                    }
                    RepetitionKind::GoTo if rep.range.min() == 1 && rep.range.max() == Some(1) => {
                        Ok(vec![
                            Run::new(self.sample_test(*expression, true)?, 0, None)?,
                            Run::new(value, 1, Some(1))?,
                        ])
                    }
                    _ => Err("unsupported nonconsecutive/goto repetition range".into()),
                }
            }
            T::SequenceWithMatch {
                sequence,
                repetition: None,
                match_items,
            } => {
                if !match_items.is_empty() && !allow_match_assign {
                    return Err(
                        "sequence match items are only supported in an implication antecedent"
                            .into(),
                    );
                }
                let mut runs = self.runs(*sequence, allow_match_assign)?;
                if !match_items.is_empty() {
                    let Some(last) = runs.last_mut().filter(|r| r.min == 1 && r.max == Some(1))
                    else {
                        return Err(
                            "sequence match item requires a singleton match endpoint".into()
                        );
                    };
                    for &item in match_items {
                        let ExprKind::Assignment(AssignmentExpr {
                            target: LValue::Variable(var_id),
                            value,
                            kind: AssignmentKind::Blocking,
                            compound: false,
                            timing: None,
                        }) = &self.design.expression(item).kind
                        else {
                            return Err("unsupported sequence match item".into());
                        };
                        if !self.active_locals.contains(var_id) {
                            return Err(
                                "sequence match item must assign an in-scope property local variable"
                                    .into(),
                            );
                        }
                        if self.ever_assigned.contains(var_id) {
                            return Err(format!(
                                "property local variable '{}' cannot be assigned more than once",
                                self.design.variable(*var_id).name
                            ));
                        }
                        self.check_expr_locals(*value, true)?;
                        let guard_name = format!("local_eq{}", self.local_guards.len());
                        self.local_guards
                            .insert(guard_name.clone(), (*var_id, *value));
                        last.test = Ltl::binary(B::And, last.test.clone(), Ltl::Atom(guard_name));
                        self.assigned_locals.insert(*var_id);
                        self.ever_assigned.insert(*var_id);
                    }
                }
                Ok(runs)
            }
            T::Binary {
                op: BinaryTemporalOp::Throughout,
                left,
                right,
            } => {
                let T::Simple {
                    expression,
                    repetition: None,
                } = self.design.temporal(*left).kind
                else {
                    return Err("throughout requires a single Boolean test".into());
                };
                let guard = self.atom(expression)?;
                let mut runs = self.runs(*right, false)?;
                for r in &mut runs {
                    r.test = Ltl::binary(B::And, guard.clone(), r.test.clone());
                }
                Ok(runs)
            }
            T::SequenceConcat(elems) => {
                let mut runs: Vec<Run> = Vec::new();
                for (i, e) in elems.iter().enumerate() {
                    let d = e.delay;
                    let offset = u32::from(i != 0);
                    let right = self.runs(e.sequence, allow_match_assign)?;
                    if i == 0 && d.min() == 0 && right.iter().all(|r| r.min == 0) {
                        // The VIR does not distinguish an implicit first
                        // element from leading ##0 (fusion with a nonempty 1).
                        return Err(
                            "nullable leading sequence requires explicit fusion semantics".into(),
                        );
                    }
                    if i != 0 && d.max() == Some(0) {
                        let Some((last, (first, rest))) = runs
                            .last_mut()
                            .zip(right.split_first())
                            .filter(|(l, (r, _))| {
                                l.min == 1 && l.max == Some(1) && r.min == 1 && r.max == Some(1)
                            })
                        else {
                            return Err(
                                "##0 requires an exact singleton at each joined endpoint".into()
                            );
                        };
                        last.test = Ltl::binary(B::And, last.test.clone(), first.test.clone());
                        runs.extend_from_slice(rest);
                        continue;
                    }
                    if d.min() < offset {
                        return Err(
                            "sequence fusion (non-leading ##0) needs endpoint intersection".into(),
                        );
                    }
                    if d.max() != Some(offset) {
                        runs.push(Run::new(
                            Ltl::Constant(true),
                            d.min() - offset,
                            d.max().map(|v| v - offset),
                        )?);
                    }
                    runs.extend(right);
                }
                Ok(runs)
            }
            _ => Err(format!(
                "unsupported SERE operand at temporal node {}",
                id.0
            )),
        }
    }
}

fn shift(mut value: Ltl, count: u32) -> Result<Ltl, String> {
    if count > 256 {
        return Err("nexttime expansion exceeds 256; supply a future adapter".into());
    }
    for _ in 0..count {
        value = Ltl::unary(U::Next, value);
    }
    Ok(value)
}
