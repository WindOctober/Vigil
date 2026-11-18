use super::*;
use crate::abstraction::{
    Edge, Graph, Node, NodeId, RankCertificate, TransitionSelection, WitnessRoute,
};
use crate::environment::{Condition, Contract};

fn integral_four_state(ty: &VirType) -> Result<bool> {
    match ty {
        VirType::Integral { four_state, .. } | VirType::PackedStruct { four_state, .. } => {
            Ok(*four_state)
        }
        VirType::PackedArray { element, .. } => integral_four_state(element),
        _ => Err(FrontendError("node predicates must be integral".into())),
    }
}

impl Lowerer {
    pub(super) fn abstraction(&mut self) -> Result<Graph> {
        let model = self.session.pin_mut().model()?;
        let scope = *self
            .scopes
            .get(&model.scope)
            .ok_or_else(|| FrontendError("model scope was not lowered".into()))?;
        let observer_scope =
            self.design
                .add_scope(ScopeId::ROOT, ScopeKind::Block, "$proof_observers");
        let mut observations = Vec::new();
        for observer in &model.observations {
            let raw = self.session.pin_mut().symbol(observer.symbol)?;
            let ty = self.ty(raw.ty)?;
            let source = self.source(&raw.source);
            let id = self.design.add_variable(Variable {
                id: VariableId(0),
                name: raw.name,
                scope: observer_scope,
                ty,
                lifetime: VariableLifetime::Static,
                is_const: false,
                initializer: None,
                source,
            });
            self.design.mark_observation(id);
            self.bindings.insert(observer.symbol, Binding::Variable(id));
            observations.push(crate::abstraction::Observation {
                variable: id,
                kind: observer.kind.clone(),
                target: observer.target.clone(),
            });
        }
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
            observations,
            route: None,
            regions: Vec::new(),
        };
        if !model.target.is_empty() {
            let candidates: Vec<_> = self
                .design
                .properties()
                .iter()
                .filter(|p| {
                    self.design.instance_scope(p.scope) == Some(scope)
                        && p.name == model.target
                        && p.kind == PropertyKind::Assert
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
        }
        graph.contract = crate::environment::extract(&self.design, graph.contract.target)
            .map_err(FrontendError)?;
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
            } else if entry.role != "vig_edge"
                && entry.role != "vig_rank"
                && entry.role != "vig_invariant"
            {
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
            .iter()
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
                name: entry.name.clone(),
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
        graph.regions = graph.nodes.iter().map(|node| node.predicate).collect();
        for entry in model.entries.iter().filter(|e| e.role == "vig_invariant") {
            let invariant = self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?;
            for name in entry.on.split(',').map(str::trim) {
                let id = *nodes
                    .get(name)
                    .ok_or_else(|| FrontendError(format!("unknown invariant node: {name}")))?;
                let previous = graph.nodes[id.0].predicate;
                let source = self.source(&entry.source);
                graph.nodes[id.0].predicate = self.design.add_expr(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::LogicalAnd,
                        left: previous,
                        right: invariant,
                    },
                    // Logical conjunction produces an unsigned scalar; either
                    // operand can require four-state evaluation (IEEE 11.4.7).
                    ty: VirType::Integral {
                        width: BitWidth(1),
                        signed: false,
                        four_state: integral_four_state(&self.design.expression(previous).ty)?
                            || integral_four_state(&self.design.expression(invariant).ty)?,
                    },
                    source,
                });
            }
        }
        if !model.cycle.is_empty() {
            graph.route = Some(bind_route(
                &graph,
                model.clause,
                &model.prefix,
                &model.cycle,
                &model.recurrent,
            )?);
        }
        Ok(graph)
    }
}

fn bind_route(
    graph: &Graph,
    clause: String,
    prefix: &str,
    cycle: &str,
    recurrent: &str,
) -> Result<WitnessRoute> {
    let index = |name: &str| {
        let name = name.trim();
        graph
            .edges()
            .iter()
            .position(|edge| edge.name == name)
            .ok_or_else(|| FrontendError(format!("unknown lasso edge: {name:?}")))
    };
    let prefix = (!prefix.is_empty())
        .then(|| prefix.split(','))
        .into_iter()
        .flatten();
    let loop_start = prefix.clone().count();
    if loop_start + cycle.split(',').count() > 128 {
        return Err(FrontendError(
            "a lasso admits at most 128 explicit global steps".into(),
        ));
    }
    let edges = prefix
        .chain(cycle.split(','))
        .map(index)
        .collect::<Result<Vec<_>>>()?;
    let connected = |a: usize, b: usize| graph.edges()[a].to == graph.edges()[b].from;
    if edges.windows(2).any(|w| !connected(w[0], w[1]))
        || !connected(*edges.last().unwrap(), edges[loop_start])
    {
        return Err(FrontendError(
            "disconnected graph route or open cycle".into(),
        ));
    }
    let recurrent = if recurrent.is_empty() {
        None
    } else {
        Some(
            graph
                .find_node(recurrent)
                .ok_or_else(|| FrontendError(format!("unknown recurrent node: {recurrent}")))?,
        )
    };
    Ok(WitnessRoute {
        clause,
        edges,
        loop_start,
        recurrent,
    })
}
