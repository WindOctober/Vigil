use crate::abstraction::Graph;
use crate::solver::{Error, Result};
use crate::vir::*;

pub(super) struct Target {
    pub goal: ExprId,
    pub disable: Option<ExprId>,
    pub clock: SignalId,
    pub edge: EdgeKind,
}

pub(super) fn extract(design: &Design, graph: &Graph) -> Result<Target> {
    let contract = graph.contract();
    let property = contract
        .target
        .ok_or_else(|| Error("liveness requires vig_target".into()))?;
    let property = design.property(property);
    if property.kind != PropertyKind::Assert {
        return Err(Error("liveness target must be an RTL assertion".into()));
    }
    let TemporalExprKind::Clocking { timing, expression } =
        design.temporal(property.expression).kind
    else {
        return Err(Error(
            "unsupported liveness target: explicit outer clock required".into(),
        ));
    };
    if contract.clock_progress != Some(timing) {
        return Err(Error(
            "liveness requires explicit progress of the target clock".into(),
        ));
    }
    let TimingControlKind::SignalEvent {
        edge: edge @ (EdgeKind::PosEdge | EdgeKind::NegEdge),
        expression: clock,
        iff: None,
    } = design.timing(timing).kind
    else {
        return Err(Error("unsupported liveness target clock".into()));
    };
    let ExprKind::Signal(clock) = design.expression(clock).kind else {
        return Err(Error("liveness target clock must be a direct input".into()));
    };
    let clock = design
        .resolve_input_alias(clock)
        .ok_or_else(|| Error("liveness clock is not a transparent input-port connection".into()))?;
    let (disable, expression) = match design.temporal(expression).kind {
        TemporalExprKind::DisableIff {
            condition,
            expression,
        } => (Some(condition), expression),
        _ => (None, expression),
    };
    let TemporalExprKind::Unary {
        op: UnaryTemporalOp::SEventually,
        operand,
        range: None,
    } = design.temporal(expression).kind
    else {
        return Err(Error(
            "unsupported liveness target: unbounded s_eventually required".into(),
        ));
    };
    let TemporalExprKind::Simple {
        expression: goal,
        repetition: None,
    } = design.temporal(operand).kind
    else {
        return Err(Error(
            "unsupported liveness target: current-state eventuality operand required".into(),
        ));
    };
    Ok(Target {
        goal,
        disable,
        clock,
        edge,
    })
}

pub(super) use crate::symbolic::transition::event_condition as event;
