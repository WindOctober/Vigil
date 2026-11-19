//! Exact extraction of supported SVA into LTL on ONE infinite sampling trace.
//! No response-pattern recognition or history synthesis occurs here. Unsupported
//! clocks and sequence forms fail explicitly, not approximately.
use super::Contract;
use super::cancellation::{self, Cancellation, CancellationEvent, Observations};
use super::ltl::{Binary as B, Ltl, Unary as U};
use crate::symbolic::formula::{BoolTerm, Formula};
use crate::vir::*;
use std::collections::BTreeMap;

#[derive(Debug)]
pub struct SourceContract {
    pub contract: Contract,
    pub timing: TimingId,
    /// Fixed host bindings; the candidate may reference these names, not rebind them.
    pub atoms: BTreeMap<String, ExprId>,
    pub cancellations: Vec<Cancellation>,
    pub target: PropertyId,
}

impl SourceContract {
    pub fn read(design: &Design, target: PropertyId) -> Result<Self, String> {
        let property = design.property(target);
        if property.kind != PropertyKind::Assert {
            return Err("logical target must be a static RTL assertion".into());
        }
        let (timing, body) = envelope(design, property)?;
        let clock = crate::environment::clock(design, timing)?;
        let mut converter = Converter {
            design,
            atoms: BTreeMap::new(),
            cancellations: Vec::new(),
        };
        let target_formula = converter.assertion(body)?;
        let mut assumptions = Ltl::Constant(true);
        for property in design.properties() {
            if matches!(property.kind, PropertyKind::Assume | PropertyKind::Restrict) {
                let (timing, body) = envelope(design, property)?;
                if crate::environment::clock(design, timing)? != clock {
                    return Err(format!(
                        "{}: temporal premise uses a different sampling clock",
                        property.name
                    ));
                }
                assumptions = Ltl::binary(B::And, assumptions, converter.assertion(body)?);
            }
        }
        // Procedural/initial input constraints remain in the RTL transition and
        // initialization components. Only static temporal premises are reduced.
        Ok(Self {
            contract: Contract {
                target: target_formula,
                assumptions,
            },
            timing,
            atoms: converter.atoms,
            cancellations: converter.cancellations,
            target,
        })
    }

    pub fn describe(&self, design: &Design, files: &[String]) -> serde_json::Value {
        let source = |id: ExprId| {
            design.expression(id).source.and_then(|span| {
                let path = files.get(span.file as usize)?;
                let text = std::fs::read_to_string(path).ok()?;
                Some(
                    serde_json::json!({"file": path, "start": span.start, "end": span.end,
                "text": text.get(span.start as usize..span.end as usize)}),
                )
            })
        };
        let atoms: Vec<_> = self.atoms.iter().map(|(name, id)| {
            let expr = design.expression(*id);
            let history = self.sampled_operand(design, name).and_then(|(value, _)| {
                crate::symbolic::logic::shape(&design.expression(value).ty).ok().map(|(width, ..)|
                    serde_json::json!({"vig_observe":"sampled_operand","vig_of":name,"width":width}))
            });
            serde_json::json!({"name":name,"expression_id":id.0,"expression":format!("{:?}",expr.kind),"source":source(*id),"graph_history":history})
        }).collect();
        serde_json::json!({
            "component":"logical_reduction", "property_proved":false,
            "target_name":design.property(self.target).name,
            "semantics":"infinite trace of the declared sampling event; RTL progress not established here",
            "clock":format!("{:?}",design.timing(self.timing).kind),
            "original_target":self.contract.target.to_string(),
            "original_temporal_assumptions":self.contract.assumptions.to_string(),
            "atoms":atoms,
            "cancellations":self.cancellations.iter().map(|c| serde_json::json!({
                "condition_expression_id":c.condition.0,
                "condition":format!("{:?}", design.expression(c.condition).kind),
                "source":source(c.condition),
                "disabled_ap":c.disabled,"interrupted_ap":c.interrupted,
                "graph_history":c.interrupted.as_ref().map(|name| serde_json::json!({"vig_observe":"cancel_history","vig_of":name})),
                "disabled_semantics":"unsampled disable condition at current assertion evaluation",
                "interrupted_semantics":"cancellation since previous sample, including current disable; only affects attempts started earlier",
                "binding":"host-owned event observations; never free RTL inputs or agent assumptions"
            })).collect::<Vec<_>>(),
            "candidate_fields":{"histories":[{"name":"history_name","initial":false,"update":"Boolean expression over current AP and histories"}],
                "target":"Boolean combination of GF/FG state predicates", "assumptions":"Boolean combination of GF/FG state predicates"}
        })
    }

    /// Return the exact operand and resolved clock of a value-change AP.
    /// A graph alias must not select a signal by spelling or create new history.
    pub(crate) fn sampled_operand(&self, design: &Design, ap: &str) -> Option<(ExprId, TimingId)> {
        match design.expression(*self.atoms.get(ap)?).kind {
            ExprKind::SampledValue(SampledValueExpr::ValueChange {
                value,
                clock: SamplingClock::Resolved(timing),
                ..
            }) => Some((value, timing)),
            _ => None,
        }
    }

    /// Bind one execution observation to the sample-word interface. The caller
    /// must cover all cancellation events, not merely compare sampled reset
    /// levels. `values` are definite-satisfaction values sampled before RTL
    /// updates. Feed the resulting APs to CheckedReduction::extend on `sample`.
    pub fn observe(
        &self,
        f: &mut Formula,
        sample: BoolTerm,
        values: &BTreeMap<ExprId, BoolTerm>,
        events: &BTreeMap<ExprId, CancellationEvent>,
    ) -> Result<Observations, String> {
        let atoms = self
            .atoms
            .iter()
            .map(|(name, id)| {
                values
                    .get(id)
                    .cloned()
                    .map(|v| (name.clone(), v))
                    .ok_or_else(|| format!("missing sampled expression {}", id.0))
            })
            .collect::<Result<_, _>>()?;
        cancellation::observe(&self.cancellations, f, sample, events, atoms)
    }
}

fn envelope(design: &Design, property: &Property) -> Result<(TimingId, TemporalId), String> {
    if property
        .actions
        .pass
        .iter()
        .chain(&property.actions.fail)
        .any(|id| !matches!(design.statement(*id), Statement::Empty))
    {
        return Err(format!(
            "{}: assertion actions are not a propositional LTL formula",
            property.name
        ));
    }
    match design.temporal(property.expression).kind {
        TemporalExprKind::Clocking { timing, expression } => Ok((timing, expression)),
        _ => Err(format!(
            "{}: expected an outer sampling clock",
            property.name
        )),
    }
}

struct Converter<'a> {
    design: &'a Design,
    atoms: BTreeMap<String, ExprId>,
    cancellations: Vec<Cancellation>,
}

impl Converter<'_> {
    fn assertion(&mut self, body: TemporalId) -> Result<Ltl, String> {
        let converted = if let TemporalExprKind::DisableIff {
            condition,
            expression,
        } = self.design.temporal(body).kind
        {
            let value = self.convert(expression)?;
            let binding = if let Some((i, c)) = self
                .cancellations
                .iter_mut()
                .enumerate()
                .find(|(_, c)| c.condition == condition)
            {
                if !value.is_state() && c.interrupted.is_none() {
                    c.interrupted = Some(format!("cancel{i}_since"));
                }
                c.clone()
            } else {
                let i = self.cancellations.len();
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
        Ok(Ltl::unary(U::Always, converted))
    }
    fn atom(&mut self, expression: ExprId) -> Ltl {
        let name = self
            .atoms
            .iter()
            .find_map(|(name, id)| (*id == expression).then(|| name.clone()))
            .unwrap_or_else(|| format!("ap{}", self.atoms.len()));
        self.atoms.insert(name.clone(), expression);
        Ltl::Atom(name)
    }

    fn convert(&mut self, id: TemporalId) -> Result<Ltl, String> {
        use BinaryTemporalOp as TB;
        use UnaryTemporalOp as TU;
        let node = self.design.temporal(id);
        Ok(match &node.kind {
            TemporalExprKind::Simple {
                expression,
                repetition: None,
            } => self.atom(*expression),
            TemporalExprKind::Unary { op, operand, range } => {
                let value = self.convert(*operand)?;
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
                // A sequence antecedent can have multiple endpoints. Only a
                // single-sample antecedent is implication at the current point.
                if matches!(op, TB::OverlappedImplication | TB::NonOverlappedImplication)
                    && !matches!(
                        self.design.temporal(*left).kind,
                        TemporalExprKind::Simple {
                            repetition: None,
                            ..
                        }
                    )
                {
                    return Err("sequence implication requires an endpoint-aware adapter".into());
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
                let a = self.convert(*left)?;
                let b = self.convert(*right)?;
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
            TemporalExprKind::SequenceConcat(elements) => {
                let mut offset = 0u32;
                let mut result = Ltl::Constant(true);
                for element in elements {
                    if element.delay.max() != Some(element.delay.min())
                        || !matches!(
                            self.design.temporal(element.sequence).kind,
                            TemporalExprKind::Simple {
                                repetition: None,
                                ..
                            }
                        )
                    {
                        return Err(
                            "only fixed-delay, single-sample concatenation is supported".into()
                        );
                    }
                    offset = offset
                        .checked_add(element.delay.min())
                        .ok_or("sequence offset overflow")?;
                    result = Ltl::binary(
                        B::And,
                        result,
                        shift(self.convert(element.sequence)?, offset)?,
                    );
                }
                result
            }
            TemporalExprKind::StrongWeak { sequence, .. } => self.convert(*sequence)?,
            _ => {
                return Err(format!(
                    "unsupported SVA envelope or sequence at {}: {:?}; not silently removed",
                    id.0, node.kind
                ));
            }
        })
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
