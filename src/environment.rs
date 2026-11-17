//! Proof premises extracted from elaborated RTL, never from graph certificates.
use crate::symbolic::formula::BoolTerm;
use crate::symbolic::transition::TransitionSystem;
use crate::vir::*;

#[derive(Clone, Debug)]
pub struct Condition {
    pub name: String,
    pub expression: ExprId,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct SampledAssumption {
    pub condition: Condition,
    /// A single-sample sequence antecedent; X/Z do not constitute a match.
    pub trigger: Option<ExprId>,
    pub timing: TimingId,
    pub disable: Option<ExprId>,
}

/// A source recurrence/response premise, never a per-step constraint.
#[derive(Clone, Debug)]
pub struct Fairness {
    pub name: String,
    pub timing: TimingId,
    pub trigger: Option<ExprId>,
    pub goal: ExprId,
    pub disable: Option<ExprId>,
}

#[derive(Clone, Debug, Default)]
pub struct Contract {
    pub target: Option<PropertyId>,
    pub assumptions: Vec<Condition>,
    pub sampled: Vec<SampledAssumption>,
    pub requirements: Vec<Condition>,
    pub fairness: Vec<Fairness>,
    /// Source strong-next assumptions require continued sampling after a first event.
    pub clock_progress: Option<TimingId>,
}

fn no_actions(design: &Design, actions: &AssertionActionBlock) -> bool {
    actions
        .pass
        .iter()
        .chain(&actions.fail)
        .all(|id| matches!(design.statement(*id), Statement::Empty))
}

/// Only straight-line assumption observers have settled-boundary semantics here.
/// Mixed imperative blocks retain their execution position and are not extracted.
pub(crate) fn combinational_assumptions(
    design: &Design,
    process: &Process,
) -> Result<Vec<Condition>, String> {
    fn walk(
        design: &Design,
        process: &Process,
        id: StatementId,
        out: &mut Vec<Condition>,
    ) -> Result<(), String> {
        match design.statement(id) {
            Statement::Empty => Ok(()),
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                for id in statements {
                    walk(design, process, *id, out)?;
                }
                Ok(())
            }
            Statement::ImmediateAssertion {
                kind: ImmediateAssertionKind::Assume,
                timing: ImmediateAssertionTiming::Simple,
                condition,
                actions,
            } if no_actions(design, actions) => {
                out.push(Condition {
                    name: format!("P{}:assume:{}", process.id.0, id.0),
                    expression: *condition,
                    source: process.source,
                });
                Ok(())
            }
            _ => Err("unsupported combinational assumption observer; only simple action-free assume statements are supported".into()),
        }
    }
    let mut out = Vec::new();
    walk(design, process, process.body, &mut out)?;
    Ok(out)
}

pub(crate) fn clock(design: &Design, timing: TimingId) -> Result<(SignalId, EdgeKind), String> {
    let TimingControlKind::SignalEvent {
        edge: edge @ (EdgeKind::PosEdge | EdgeKind::NegEdge),
        expression,
        iff: None,
    } = design.timing(timing).kind
    else {
        return Err(
            "source assumptions require a single unqualified rising or falling clock".into(),
        );
    };
    let ExprKind::Signal(signal) = design.expression(expression).kind else {
        return Err("source assumption clock must be a direct signal".into());
    };
    let signal = design
        .resolve_input_alias(signal)
        .ok_or("source assumption clock is not a transparent input-port connection")?;
    Ok((signal, edge))
}

/// Remove only a provably inactive literal/parameter disable from an assumption.
/// A cancellable strong-next premise must not become unconditional clock progress.
fn without_inactive_disable(design: &Design, temporal: TemporalId) -> TemporalId {
    if let TemporalExprKind::DisableIff {
        condition,
        expression,
    } = design.temporal(temporal).kind
        && let ExprKind::Constant(value) = &design.expression(condition).kind
        && value
            .value
            .iter()
            .chain(&value.x_mask)
            .chain(&value.z_mask)
            .all(|word| *word == 0)
    {
        expression
    } else {
        temporal
    }
}

/// Recognize the current-state eventuality rule shared by assumptions and goals.
/// Recognition alone does not establish progress or introduce an environment premise.
pub(crate) fn eventuality(design: &Design, body: TemporalId) -> Option<(Option<ExprId>, ExprId)> {
    let state = |id| match design.temporal(id).kind {
        TemporalExprKind::Simple {
            expression,
            repetition: None,
        } => Some(expression),
        _ => None,
    };
    let (trigger, body) = match design.temporal(body).kind {
        TemporalExprKind::Binary {
            op: BinaryTemporalOp::OverlappedImplication,
            left,
            right,
        } => (Some(state(left)?), right),
        _ => (None, body),
    };
    match design.temporal(body).kind {
        TemporalExprKind::Unary {
            op: UnaryTemporalOp::SEventually,
            operand,
            range: None,
        } => Some((trigger, state(operand)?)),
        _ => None,
    }
}

pub(crate) fn extract(design: &Design, target: Option<PropertyId>) -> Result<Contract, String> {
    let mut result = Contract {
        target,
        ..Default::default()
    };
    let mut progress = Vec::new();
    for process in design.processes() {
        if process.kind == ProcessKind::AlwaysComb && process.direct_writes(design).is_empty() {
            result
                .assumptions
                .extend(combinational_assumptions(design, process)?);
        }
    }
    for property in design
        .properties()
        .iter()
        .filter(|p| matches!(p.kind, PropertyKind::Assume | PropertyKind::Restrict))
    {
        if !no_actions(design, &property.actions) {
            return Err(format!(
                "unsupported source assumption actions: {}",
                property.name
            ));
        }
        let TemporalExprKind::Clocking { timing, expression } =
            design.temporal(property.expression).kind
        else {
            return Err(format!(
                "unsupported source assumption without explicit clock: {}",
                property.name
            ));
        };
        clock(design, timing)?;
        let expression = without_inactive_disable(design, expression);
        let (disable, body) = match design.temporal(expression).kind {
            TemporalExprKind::DisableIff {
                condition,
                expression,
            } => (Some(condition), expression),
            _ => (None, expression),
        };
        let (trigger, consequent) = match design.temporal(body).kind {
            TemporalExprKind::Binary {
                op: BinaryTemporalOp::OverlappedImplication,
                left,
                right,
            } => {
                let TemporalExprKind::Simple {
                    expression,
                    repetition: None,
                } = design.temporal(left).kind
                else {
                    return Err(format!(
                        "unsupported source fairness antecedent: {}",
                        property.name
                    ));
                };
                (Some(expression), right)
            }
            _ => (None, body),
        };
        if let Some((trigger, goal)) = eventuality(design, body) {
            result.fairness.push(Fairness {
                name: property.name.clone(),
                timing,
                trigger,
                goal,
                disable,
            });
            continue;
        }
        match design.temporal(consequent).kind {
            TemporalExprKind::Simple {
                expression,
                repetition: None,
            } => {
                result.sampled.push(SampledAssumption {
                    condition: Condition {
                        name: property.name.clone(),
                        expression,
                        source: property.source,
                    },
                    trigger,
                    timing,
                    disable,
                });
            }
            TemporalExprKind::Unary {
                op: UnaryTemporalOp::SNextTime,
                operand,
                range: None,
            } if disable.is_none() && trigger.is_none() => {
                let TemporalExprKind::Simple {
                    expression,
                    repetition: None,
                } = design.temporal(operand).kind
                else {
                    return Err(format!(
                        "unsupported source progress premise: {}",
                        property.name
                    ));
                };
                let ExprKind::Constant(ref value) = design.expression(expression).kind else {
                    return Err(format!(
                        "source progress premise must be s_nexttime 1'b1: {}",
                        property.name
                    ));
                };
                if value.width.get() != 1
                    || value.value != [1]
                    || value.x_mask != [0]
                    || value.z_mask != [0]
                {
                    return Err(format!(
                        "source progress premise must be s_nexttime 1'b1: {}",
                        property.name
                    ));
                }
                progress.push(timing);
            }
            _ => {
                return Err(format!(
                    "unsupported source assumption temporal form: {}",
                    property.name
                ));
            }
        }
    }
    if let Some(target) = target
        && let TemporalExprKind::Clocking { timing, .. } =
            design.temporal(design.property(target).expression).kind
    {
        for premise in progress {
            if clock(design, premise)? == clock(design, timing)? {
                result.clock_progress = Some(timing);
            }
        }
    }
    Ok(result)
}

/// Clocked assumptions constrain only their sampling events and use preponed values.
/// Use the paired design and graph contract from one lowering result, with all
/// contract expressions requested in the transition system. This predicate is
/// separate from the raw RTL relation and from persistent boundary assumptions.
pub fn step_constraints(
    design: &Design,
    contract: &Contract,
    system: &mut TransitionSystem,
) -> Result<BoolTerm, String> {
    let (_, mut result) = system.clock_constraints();
    for assumption in &contract.sampled {
        let (signal, edge) = clock(design, assumption.timing)?;
        let input = system
            .inputs
            .iter()
            .find(|i| i.signal == signal)
            .ok_or("source assumption clock must be an external input")?
            .clone();
        let event = crate::symbolic::transition::event_condition(&mut system.formula, &input, edge)
            .map_err(|e| e.to_string())?;
        let value = system.pre_expressions[&assumption.condition.expression].clone();
        let mut holds = system.formula.is_true(value);
        if let Some(trigger) = assumption.trigger {
            let matched = system
                .formula
                .is_true(system.pre_expressions[&trigger].clone());
            let not_matched = system.formula.not(matched);
            holds = system.formula.or(not_matched, holds);
        }
        let not_event = system.formula.not(event);
        let allowed = system.formula.or(not_event, holds);
        // The predicate is sampled before execution; disable is unsampled and
        // evaluated after the atomic update (including nonblocking assignments).
        let allowed = if let Some(disable) = assumption.disable {
            let cancelled = system
                .formula
                .is_true(system.post_expressions[&disable].clone());
            system.formula.or(allowed, cancelled)
        } else {
            allowed
        };
        result = system.formula.and(result, allowed);
    }
    Ok(result)
}
