use super::*;
use crate::abstraction::{
    Condition, Contract, Edge, Graph, Node, NodeId, RankCertificate, TransitionSelection,
};

impl Lowerer {
    pub(super) fn abstraction(&mut self) -> Result<Graph> {
        let model = self.session.pin_mut().model()?;
        let scope = *self
            .scopes
            .get(&model.scope)
            .ok_or_else(|| FrontendError("model scope was not lowered".into()))?;
        // Model helpers are declarations in a separate non-hardware scope.
        if !model.functions.is_empty() {
            let helper_scope =
                self.design
                    .add_scope(ScopeId::ROOT, ScopeKind::Block, "$model_helpers");
            for &raw in &model.functions {
                self.declare(raw, helper_scope, true)?;
                let Binding::Function(id) = self.binding(raw)? else {
                    return Err(FrontendError("model helper is not a function".into()));
                };
                self.design.mark_model_function(id);
            }
            self.fill()?;
        }
        let mut graph = Graph {
            name: model.name,
            scope,
            nodes: Vec::new(),
            edges: Vec::new(),
            outgoing: Vec::new(),
            contract: Contract::default(),
            ranks: Vec::new(),
        };
        if !model.target.is_empty() {
            let candidates: Vec<_> = self
                .design
                .properties()
                .iter()
                .filter(|p| {
                    p.scope == scope && p.name == model.target && p.kind == PropertyKind::Assert
                })
                .collect();
            if candidates.len() != 1 {
                return Err(FrontendError(format!(
                    "vig_target must select exactly one RTL assertion in the model scope: {}",
                    model.target
                )));
            }
            let target = candidates[0];
            graph.contract.target = Some(target.id);
            if model.clock_progress {
                let TemporalExprKind::Clocking { timing, .. } =
                    self.design.temporal(target.expression).kind
                else {
                    return Err(FrontendError(
                        "clock progress requires an explicitly clocked target".into(),
                    ));
                };
                if !matches!(
                    self.design.timing(timing).kind,
                    TimingControlKind::SignalEvent {
                        edge: EdgeKind::PosEdge | EdgeKind::NegEdge,
                        iff: None,
                        ..
                    }
                ) {
                    return Err(FrontendError(
                        "clock progress requires a single unqualified rising or falling edge"
                            .into(),
                    ));
                }
                graph.contract.clock_progress = Some(timing);
            }
        }
        let mut names = HashSet::new();
        let mut nodes = HashMap::new();
        for entry in &model.entries {
            if !names.insert(entry.name.clone()) {
                return Err(FrontendError(format!(
                    "duplicate model property: {}",
                    entry.name
                )));
            }
            if entry.role == "vig_node" {
                let id = NodeId(graph.nodes.len());
                nodes.insert(entry.name.clone(), id);
                graph.nodes.push(Node {
                    name: entry.name.clone(),
                    predicate: self.expression(
                        entry.expr,
                        scope,
                        ExprContext::ExplicitClockOnly,
                    )?,
                    initial: entry.initial,
                    source: self.source(&entry.source),
                });
                graph.outgoing.push(Vec::new());
            } else if entry.role != "vig_edge" && entry.role != "vig_rank" {
                let condition = Condition {
                    name: entry.name.clone(),
                    expression: self.expression(
                        entry.expr,
                        scope,
                        ExprContext::ExplicitClockOnly,
                    )?,
                    source: self.source(&entry.source),
                };
                match entry.role.as_str() {
                    "vig_assume" => graph.contract.assumptions.push(condition),
                    "vig_initial_assume" => graph.contract.initial_assumptions.push(condition),
                    "vig_require" => graph.contract.requirements.push(condition),
                    _ => return Err(FrontendError("unsupported model property role".into())),
                }
            }
        }
        if !graph.nodes.iter().any(|node| node.initial) {
            return Err(FrontendError(
                "model requires at least one initial node".into(),
            ));
        }
        for entry in model.entries.iter().filter(|e| e.role == "vig_rank") {
            let mut region = Vec::new();
            for name in entry.region.split(',').map(str::trim) {
                let id = nodes.get(name).copied().ok_or_else(|| {
                    FrontendError(format!(
                        "rank {} references unknown region node {name}",
                        entry.name
                    ))
                })?;
                if region.contains(&id) {
                    return Err(FrontendError(format!("duplicate rank region node: {name}")));
                }
                region.push(id);
            }
            region.sort_by_key(|id| id.0);
            graph.ranks.push(RankCertificate {
                name: entry.name.clone(),
                expression: self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?,
                region,
                source: self.source(&entry.source),
            });
        }
        for entry in model
            .entries
            .into_iter()
            .filter(|entry| entry.role == "vig_edge")
        {
            let endpoint = |name: &str| {
                nodes.get(name).copied().ok_or_else(|| {
                    FrontendError(format!(
                        "edge {} references unknown node {name}",
                        entry.name
                    ))
                })
            };
            let from = endpoint(&entry.from)?;
            let to = endpoint(&entry.to)?;
            graph.outgoing[from.0].push(graph.edges.len());
            graph.edges.push(Edge {
                name: entry.name,
                from,
                to,
                transitions: if entry.transitions.is_empty() {
                    TransitionSelection::All
                } else {
                    entry.transitions.parse().map_err(FrontendError)?
                },
                guard: self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?,
                source: self.source(&entry.source),
            });
        }
        Ok(graph)
    }
}
