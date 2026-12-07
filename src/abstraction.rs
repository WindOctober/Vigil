//! Predicate graphs are proof candidates, not executable replacements for RTL.
//! All expressions belong to the accompanying VIR design. A predicate holds only
//! when its one-bit result is 1; X and Z do not establish membership.

use crate::environment::Contract;
use crate::symbolic::transition::TransitionId;
use crate::vir::{ExprId, ScopeId, SourceSpan};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TransitionSelection {
    All,
    Only(Vec<TransitionId>),
}

impl TransitionSelection {
    pub fn contains(&self, id: TransitionId) -> bool {
        match self {
            Self::All => true,
            Self::Only(ids) => ids.contains(&id),
        }
    }
}

impl std::str::FromStr for TransitionSelection {
    type Err = String;
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        if text.trim() == "*" {
            return Ok(Self::All);
        }
        if text.trim() == "none" {
            return Ok(Self::Only(vec![]));
        }
        let mut ids = Vec::new();
        for item in text.split(',') {
            let id = item.trim().parse()?;
            if ids.contains(&id) {
                return Err(format!("duplicate transition reference: {id}"));
            }
            ids.push(id);
        }
        Ok(Self::Only(ids))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct NodeId(pub usize);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Node {
    pub(crate) lemmas: Option<Vec<usize>>,
    pub name: String,
    pub predicate: ExprId,
    /// Candidate initial coverage, never an assumption about RTL initialization.
    pub initial: bool,
    /// Scheduling hint only; never an invariant or a reduction of RTL behavior.
    pub precheck_timeout: Option<std::time::Duration>,
    pub(crate) precheck_support: Vec<(String, ExprId)>,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Edge {
    pub(crate) lemmas: Option<Vec<usize>>,
    pub name: String,
    pub from: NodeId,
    pub to: NodeId,
    /// Evaluated in the pre-state; does not constrain the concrete transition.
    pub guard: ExprId,
    /// Candidate concrete transitions covered by this abstract edge.
    pub transitions: TransitionSelection,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GhostStep {
    Sample,
    Global,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Ghost {
    pub variable: crate::vir::VariableId,
    pub name: String,
    pub init: ExprId,
    pub next: ExprId,
    pub step: GhostStep,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Graph {
    pub(crate) lemmas: Vec<StateLemma>,
    pub(crate) goal_lemmas: Vec<usize>,
    pub(crate) smt_timeout: std::time::Duration,
    pub(crate) inspect_smt: bool,
    pub(crate) name: String,
    pub(crate) scope: ScopeId,
    pub(crate) nodes: Vec<Node>,
    pub(crate) edges: Vec<Edge>,
    pub(crate) outgoing: Vec<Vec<usize>>,
    pub(crate) contract: Contract,
    pub(crate) ranks: Vec<RankCertificate>,
    pub(crate) ghosts: Vec<Ghost>,
    pub(crate) observations: Vec<Observation>,
    pub(crate) route: Option<WitnessRoute>,
    /// Original region predicates, before attaching checked invariants.
    pub(crate) regions: Vec<ExprId>,
}

/// A candidate theorem, not an environment premise. Dependencies precede it in replay order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StateLemma {
    pub name: String,
    pub predicate: ExprId,
    pub dependencies: Vec<usize>,
    pub implication: bool,
}

/// An ordered walk over this graph's edges; repetitions are significant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct WitnessRoute {
    pub clause: String,
    pub edges: Vec<usize>,
    pub prefix_trace: Option<crate::verification::concrete_trace::Trace>,
    pub cycle_trace: Option<crate::verification::concrete_trace::Trace>,
    pub loop_start: usize,
    pub prefix_segments: Vec<std::ops::Range<usize>>,
    pub recurrent: Option<NodeId>,
}

/// A numeric state expression bound to a complete goal-avoiding SCC.
/// This is an untrusted progress certificate, never an environmental premise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RankCertificate {
    pub(crate) lemmas: Option<Vec<usize>>,
    pub name: String,
    pub expression: ExprId,
    pub extra: Vec<(String, ExprId)>,
    /// Optional sampled strict-descent trigger; its recurrence is a proof obligation.
    pub activation: Option<ExprId>,
    pub region: Vec<NodeId>,
    pub source: Option<SourceSpan>,
}

impl RankCertificate {
    /// Most significant component first (the primary rank, then parts in source order).
    pub fn components(&self) -> impl Iterator<Item = (&str, ExprId)> + '_ {
        std::iter::once((self.name.as_str(), self.expression))
            .chain(self.extra.iter().map(|(name, id)| (name.as_str(), *id)))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Observation {
    pub variable: crate::vir::VariableId,
    pub kind: String,
    pub target: String,
}

impl Graph {
    pub(crate) fn node_lemmas(&self, id: NodeId) -> &[usize] {
        self.nodes[id.0]
            .lemmas
            .as_deref()
            .unwrap_or(&self.goal_lemmas)
    }
    pub(crate) fn edge_lemmas(&self, id: usize) -> &[usize] {
        self.edges[id]
            .lemmas
            .as_deref()
            .unwrap_or(&self.goal_lemmas)
    }
    pub(crate) fn rank_lemmas<'a>(&'a self, rank: &'a RankCertificate) -> &'a [usize] {
        rank.lemmas.as_deref().unwrap_or(&self.goal_lemmas)
    }
    pub(crate) fn initial_lemmas(&self) -> Vec<usize> {
        lemma_union(self.initial_nodes().map(|(id, _)| self.node_lemmas(id)))
    }
    pub(crate) fn region_lemmas(&self, region: &[usize], kept: &[bool]) -> Vec<usize> {
        let nodes = region.iter().map(|&n| self.node_lemmas(NodeId(n)));
        let edges =
            self.edges.iter().enumerate().filter(|(i, e)| {
                kept[*i] && region.contains(&e.from.0) && region.contains(&e.to.0)
            });
        lemma_union(nodes.chain(edges.map(|(i, _)| self.edge_lemmas(i))))
    }

    pub fn ghosts(&self) -> &[Ghost] {
        &self.ghosts
    }

    pub fn observations(&self) -> &[Observation] {
        &self.observations
    }
    pub fn region_predicate(&self, node: NodeId) -> ExprId {
        self.regions[node.0]
    }

    pub fn ranks(&self) -> &[RankCertificate] {
        &self.ranks
    }
    /// State expressions required by coverage checking, excluding the temporal target.
    pub fn state_expressions(&self) -> Vec<ExprId> {
        self.nodes
            .iter()
            .map(|n| n.predicate)
            .chain(
                self.nodes
                    .iter()
                    .flat_map(|n| n.precheck_support.iter().map(|(_, id)| *id)),
            )
            .chain(self.ghosts.iter().flat_map(|g| [g.init, g.next]))
            .chain(self.regions.iter().copied())
            .chain(self.lemmas.iter().map(|l| l.predicate))
            .chain(self.edges.iter().map(|e| e.guard))
            .chain(
                self.contract
                    .assumptions
                    .iter()
                    .chain(&self.contract.requirements)
                    .map(|c| c.expression),
            )
            .chain(self.contract.sampled.iter().flat_map(|a| {
                std::iter::once(a.condition.expression)
                    .chain(a.trigger)
                    .chain(a.disable)
            }))
            .collect()
    }
    pub fn contract(&self) -> &Contract {
        &self.contract
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn scope(&self) -> ScopeId {
        self.scope
    }
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }
    pub fn find_node(&self, name: &str) -> Option<NodeId> {
        self.nodes
            .iter()
            .position(|node| node.name == name)
            .map(NodeId)
    }
    pub fn successors(&self, node: NodeId) -> impl Iterator<Item = &Edge> {
        self.outgoing
            .get(node.0)
            .into_iter()
            .flatten()
            .map(|&edge| &self.edges[edge])
    }
    pub fn initial_nodes(&self) -> impl Iterator<Item = (NodeId, &Node)> {
        self.nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| node.initial)
            .map(|(id, node)| (NodeId(id), node))
    }
}

fn lemma_union<'a>(sets: impl Iterator<Item = &'a [usize]>) -> Vec<usize> {
    sets.flatten()
        .copied()
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}
