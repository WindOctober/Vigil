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

#[derive(Clone, Debug, Default)]
pub struct Contract {
    pub target: Option<PropertyId>,
    pub assumptions: Vec<Condition>,
    pub sampled: Vec<SampledAssumption>,
    pub requirements: Vec<Condition>,
    /// Original temporal premises for the logical layer; not per-step constraints.
    pub temporal: Vec<PropertyId>,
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
/// The original temporal premise remains intact in the elaborated design.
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

pub(crate) fn extract(design: &Design, target: Option<PropertyId>) -> Result<Contract, String> {
    let mut result = Contract {
        target,
        ..Default::default()
    };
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
            result.temporal.push(property.id);
            continue;
        };
        if clock(design, timing).is_err() {
            result.temporal.push(property.id);
            continue;
        }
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
                    result.temporal.push(property.id);
                    continue;
                };
                (Some(expression), right)
            }
            _ => (None, body),
        };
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
            _ => result.temporal.push(property.id),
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
