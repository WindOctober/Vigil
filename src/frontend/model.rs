use super::*;
use crate::abstraction::{
    Edge, Ghost, GhostStep, Graph, Node, NodeId, RankCertificate, TransitionSelection, WitnessRoute,
};
use crate::environment::{Condition, Contract};
use crate::verification::concrete_trace::{LIMIT, Trace};

fn integral_four_state(ty: &VirType) -> Result<bool> {
    match ty {
        VirType::Integral { four_state, .. } | VirType::PackedAggregate { four_state, .. } => {
            Ok(*four_state)
        }
        VirType::PackedArray { element, .. } => integral_four_state(element),
        _ => Err(FrontendError("node predicates must be integral".into())),
    }
}

fn lemma_dependencies(
    names: &str,
    available: &[crate::abstraction::StateLemma],
    missing: &str,
) -> Result<Vec<usize>> {
    let mut ids = Vec::new();
    if !names.trim().is_empty() {
        for name in names.split(',').map(str::trim) {
            if name.is_empty() {
                return Err(FrontendError("empty lemma dependency".into()));
            }
            let id = available
                .iter()
                .position(|l| l.name == name)
                .ok_or_else(|| FrontendError(format!("{missing}: {name}")))?;
            if ids.contains(&id) {
                return Err(FrontendError(format!("duplicate lemma dependency: {name}")));
            }
            ids.push(id);
        }
    }
    Ok(ids)
}

impl Lowerer {
    pub(super) fn abstraction(&mut self) -> Result<Graph> {
        let model = self.session.pin_mut().model()?;
        if !model.clause.is_empty()
            && (!model.dependencies.is_empty()
                || model
                    .entries
                    .iter()
                    .any(|e| e.has_dependencies || e.role == "vig_lemma"))
        {
            return Err(FrontendError(
                "state lemmas are not witness constraints".into(),
            ));
        }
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
            if observer.kind != "local_var"
                && !matches!(crate::symbolic::logic::shape(&ty), Ok((_, false, _)))
            {
                return Err(FrontendError(
                    "observation aliases require unsigned integral types".into(),
                ));
            }
            if observer.kind == "clock_phase"
                && !matches!(crate::symbolic::logic::shape(&ty), Ok((2, false, _)))
            {
                return Err(FrontendError(
                    "clock_phase requires a 2-bit unsigned alias".into(),
                ));
            }
            if observer.kind == "schedule_before" {
                let pair = observer.target.split_once(':');
                if !matches!(crate::symbolic::logic::shape(&ty), Ok((1, false, _)))
                    || !matches!(pair, Some((a, b)) if !a.is_empty() && !b.is_empty() && !b.contains(':'))
                {
                    return Err(FrontendError(
                        "schedule_before requires a one-bit unsigned alias and vig_of=\"A:B\""
                            .into(),
                    ));
                }
            }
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
        let mut ghost_variables = Vec::new();
        if !model.ghosts.is_empty() {
            let scope = self
                .design
                .add_scope(ScopeId::ROOT, ScopeKind::Block, "$proof_ghosts");
            for g in &model.ghosts {
                let raw = self.session.pin_mut().symbol(g.symbol)?;
                let ty = self.ty(raw.ty)?;
                crate::symbolic::transition::arrays::storage_shape(&ty)
                    .map_err(|e| FrontendError(e.to_string()))?;
                let source = self.source(&raw.source);
                let variable = self.design.add_variable(Variable {
                    id: VariableId(0),
                    name: raw.name,
                    scope,
                    ty,
                    lifetime: VariableLifetime::Static,
                    is_const: false,
                    initializer: None,
                    source,
                });
                self.design.mark_observation(variable);
                self.bindings.insert(g.symbol, Binding::Variable(variable));
                ghost_variables.push(variable);
            }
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
            lemmas: Vec::new(),
            goal_lemmas: Vec::new(),
            smt_timeout: std::time::Duration::from_secs(model.smt_seconds.into()),
            inspect_smt: model.inspect_smt,
            name: model.name,
            scope,
            nodes: Vec::new(),
            edges: Vec::new(),
            outgoing: Vec::new(),
            contract: Contract::default(),
            ranks: Vec::new(),
            observations,
            ghosts: Vec::new(),
            route: None,
            regions: Vec::new(),
        };
        if !model.target.is_empty() {
            graph.contract.target = Some(
                crate::case::resolve_scoped_assert_target(&self.design, &model.target, Some(scope))
                    .map_err(|e| FrontendError(format!("vig_target: {e}")))?,
            );
        }
        graph.contract = crate::environment::extract(&self.design, graph.contract.target)
            .map_err(FrontendError)?;
        let mut definitions = HashMap::new();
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
                    precheck_timeout: (entry.precheck_seconds != 0)
                        .then(|| std::time::Duration::from_secs(entry.precheck_seconds.into())),
                    precheck_support: Vec::new(),
                    lemmas: None,
                    source: self.source(&entry.source),
                });
                graph.outgoing.push(Vec::new());
            } else if matches!(entry.role.as_str(), "vig_ghost_init" | "vig_ghost_next") {
                let expr = self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?;
                definitions.insert((entry.on.as_str(), entry.role.as_str()), expr);
            } else if entry.role == "vig_lemma" {
                let dependencies = lemma_dependencies(
                    &entry.dependencies,
                    &graph.lemmas,
                    "expected an earlier state lemma",
                )?;
                graph.lemmas.push(crate::abstraction::StateLemma {
                    name: entry.name.clone(),
                    predicate: self.expression(
                        entry.expr,
                        scope,
                        ExprContext::ExplicitClockOnly,
                    )?,
                    dependencies,
                    implication: entry.implication,
                });
            } else if entry.role != "vig_edge"
                && entry.role != "vig_rank"
                && entry.role != "vig_rank_part"
                && entry.role != "vig_activation"
                && entry.role != "vig_precheck_support"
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
        // Declaration order, not property order, defines the triangular initial relation.
        let mut forbidden: HashSet<_> = ghost_variables.iter().copied().collect();
        for (g, variable) in model.ghosts.iter().zip(ghost_variables) {
            let name = self.design.variable(variable).name.clone();
            let definition = |role| {
                definitions
                    .get(&(name.as_str(), role))
                    .copied()
                    .ok_or_else(|| FrontendError(format!("missing {role} for {name}")))
            };
            let init = definition("vig_ghost_init")?;
            for id in self.design.expression_tree(init) {
                let kind = &self.design.expression(id).kind;
                if let ExprKind::Variable(v) = kind
                    && forbidden.contains(v)
                {
                    return Err(FrontendError(format!(
                        "vig_ghost_init for {name} may reference only earlier ghosts (got {})",
                        self.design.variable(*v).name
                    )));
                }
            }
            forbidden.remove(&variable);
            let next = definition("vig_ghost_next")?;
            let step = match g.step.as_str() {
                "sample" => GhostStep::Sample,
                "global" => GhostStep::Global,
                _ => return Err(FrontendError(format!("unknown vig_step: {}", g.step))),
            };
            graph.ghosts.push(Ghost {
                name,
                variable,
                step,
                init,
                next,
            });
        }
        graph.goal_lemmas =
            lemma_dependencies(&model.dependencies, &graph.lemmas, "unknown state lemma")?;
        let scoped = |entry: &bridge::AstModelEntry| {
            entry
                .has_dependencies
                .then(|| {
                    lemma_dependencies(&entry.dependencies, &graph.lemmas, "unknown state lemma")
                })
                .transpose()
        };
        for entry in model.entries.iter().filter(|e| e.role == "vig_node") {
            graph.nodes[nodes[&entry.name].0].lemmas = scoped(entry)?;
        }
        if model.cycle_trace.is_empty() && !graph.nodes.iter().any(|node| node.initial) {
            return Err(FrontendError(
                "model requires at least one initial node".into(),
            ));
        }
        for entry in model
            .entries
            .iter()
            .filter(|e| e.role == "vig_precheck_support")
        {
            let node = nodes
                .get(&entry.on)
                .and_then(|id| graph.nodes.get_mut(id.0))
                .filter(|n| n.precheck_timeout.is_some())
                .ok_or_else(|| {
                    FrontendError(format!(
                        "precheck support requires a hinted node: {}",
                        entry.on
                    ))
                })?;
            let expr = self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?;
            node.precheck_support.push((entry.name.clone(), expr));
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
                lemmas: scoped(entry)?,
                name: entry.name.clone(),
                expression: self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?,
                extra: Vec::new(),
                activation: None,
                region,
                source: self.source(&entry.source),
            });
        }
        for entry in model.entries.iter().filter(|e| e.role == "vig_rank_part") {
            let rank = graph
                .ranks
                .iter_mut()
                .find(|r| r.name == entry.on)
                .ok_or_else(|| {
                    FrontendError(format!("rank part references unknown rank: {}", entry.on))
                })?;
            let expr = self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?;
            rank.extra.push((entry.name.clone(), expr));
        }
        for entry in model.entries.iter().filter(|e| e.role == "vig_activation") {
            let rank = graph
                .ranks
                .iter_mut()
                .find(|r| r.name == entry.on)
                .ok_or_else(|| {
                    FrontendError(format!("activation references unknown rank: {}", entry.on))
                })?;
            if rank.activation.is_some() {
                return Err(FrontendError(format!(
                    "duplicate activation for rank {}",
                    entry.on
                )));
            }
            rank.activation =
                Some(self.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?);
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
                lemmas: scoped(entry)?,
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
        if !model.clause.is_empty() {
            graph.route = Some(bind_route(
                &graph,
                model.clause,
                &model.prefix,
                &model.cycle,
                &model.recurrent,
                model
                    .has_prefix_trace
                    .then_some(model.prefix_trace.as_str()),
                (!model.cycle_trace.is_empty()).then_some(model.cycle_trace.as_str()),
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
    prefix_trace: Option<&str>,
    cycle_trace: Option<&str>,
) -> Result<WitnessRoute> {
    let prefix_trace = prefix_trace
        .map(Trace::parse)
        .transpose()
        .map_err(FrontendError)?;
    let cycle_trace = cycle_trace
        .map(Trace::parse)
        .transpose()
        .map_err(FrontendError)?;
    if let Some(trace) = &cycle_trace {
        if trace.len == 0 {
            return Err(FrontendError(
                "vig_cycle_trace requires at least one step".into(),
            ));
        }
        if !trace.init.is_empty()
            && prefix_trace
                .as_ref()
                .is_some_and(|p| p.len != 0 || !p.init.is_empty())
        {
            return Err(FrontendError("cycle init: requires an empty prefix".into()));
        }
    }
    let index = |name: &str| {
        let name = name.trim();
        graph
            .edges()
            .iter()
            .position(|edge| edge.name == name)
            .ok_or_else(|| FrontendError(format!("unknown lasso edge: {name:?}")))
    };
    let mut edges = Vec::new();
    let mut prefix_segments = Vec::new();
    for segment in prefix.split(';').filter(|_| !prefix.is_empty()) {
        if segment.trim().is_empty() {
            return Err(FrontendError("empty lasso prefix segment".into()));
        }
        let start = edges.len();
        for name in segment.split(',') {
            edges.push(index(name)?);
        }
        prefix_segments.push(start..edges.len());
    }
    let loop_start = edges.len();
    if cycle_trace.is_some() && loop_start != 0 {
        return Err(FrontendError(
            "vig_cycle_trace requires a concrete prefix, not graph edges".into(),
        ));
    }
    for name in cycle.split(',').filter(|_| cycle_trace.is_none()) {
        edges.push(index(name)?);
    }
    let cycle_len = edges.len() - loop_start;
    if edges.len()
        + prefix_trace
            .iter()
            .chain(&cycle_trace)
            .map(|t| t.len)
            .sum::<usize>()
        > LIMIT
    {
        return Err(FrontendError(
            "a lasso admits at most 8192 total steps".into(),
        ));
    }
    let final_query = match prefix_segments.last() {
        Some(last) if prefix_segments.len() == 1 || recurrent.is_empty() => last.len() + cycle_len,
        _ => cycle_len,
    };
    if final_query > 128 || prefix_segments.iter().any(|segment| segment.len() > 128) {
        return Err(FrontendError(
            "a lasso admits at most 128 explicit global steps per query".into(),
        ));
    }
    let connected = |a: usize, b: usize| graph.edges()[a].to == graph.edges()[b].from;
    if edges.windows(2).any(|w| !connected(w[0], w[1]))
        || (cycle_trace.is_none() && !connected(*edges.last().unwrap(), edges[loop_start]))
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
        prefix_segments,
        prefix_trace,
        cycle_trace,
        recurrent,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lemma_unions_use_only_initial_nodes_or_kept_internal_edges() {
        let request = CompileRequest {
            source_files: vec!["tests/fixtures/abstraction_design.sv".into()],
            top_modules: vec!["graph_a".into()],
            include_dirs: vec![],
            defines: vec![],
            parameters: vec![],
            allow_hierarchical_const: false,
        };
        let graph = lower_with_model(
            &request,
            r#"(* vig_scope="graph_a",vig_using="L1" *) module P;
            (* vig_node,vig_initial,vig_using="L3, L1" *) property A; 1'b1; endproperty
            (* vig_node,vig_initial *) property B; 1'b1; endproperty
            (* vig_node,vig_using="L2" *) property C; 1'b1; endproperty
            (* vig_edge,vig_from="A",vig_to="B",vig_using="L2" *) property E; 1'b1; endproperty
            (* vig_edge,vig_from="A",vig_to="C",vig_using="L2" *) property F; 1'b1; endproperty
            (* vig_lemma *) property L1; 1'b1; endproperty
            (* vig_lemma *) property L2; 1'b1; endproperty
            (* vig_lemma *) property L3; 1'b1; endproperty endmodule"#,
            "scope.sva",
        )
        .unwrap()
        .graph;
        assert_eq!(graph.initial_lemmas(), [0, 2]);
        assert_eq!(graph.region_lemmas(&[0, 1], &[true, true]), [0, 1, 2]);
        assert_eq!(graph.region_lemmas(&[0, 1], &[false, true]), [0, 2]);
    }
}
