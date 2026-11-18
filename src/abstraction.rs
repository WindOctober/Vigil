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

#[derive(Clone, Debug)]
pub struct Node {
    pub name: String,
    pub predicate: ExprId,
    /// Candidate initial coverage, never an assumption about RTL initialization.
    pub initial: bool,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub name: String,
    pub from: NodeId,
    pub to: NodeId,
    /// Evaluated in the pre-state; does not constrain the concrete transition.
    pub guard: ExprId,
    /// Candidate concrete transitions covered by this abstract edge.
    pub transitions: TransitionSelection,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub(crate) name: String,
    pub(crate) scope: ScopeId,
    pub(crate) nodes: Vec<Node>,
    pub(crate) edges: Vec<Edge>,
    pub(crate) outgoing: Vec<Vec<usize>>,
    pub(crate) contract: Contract,
    pub(crate) ranks: Vec<RankCertificate>,
    pub(crate) observations: Vec<Observation>,
    pub(crate) route: Option<WitnessRoute>,
    /// Original region predicates, before attaching checked invariants.
    pub(crate) regions: Vec<ExprId>,
}

/// An ordered walk over this graph's edges; repetitions are significant.
#[derive(Clone, Debug)]
pub(crate) struct WitnessRoute {
    pub clause: String,
    pub edges: Vec<usize>,
    pub loop_start: usize,
    pub recurrent: Option<NodeId>,
}

/// A numeric state expression bound to a complete goal-avoiding SCC.
/// This is an untrusted progress certificate, never an environmental premise.
#[derive(Clone, Debug)]
pub struct RankCertificate {
    pub name: String,
    pub expression: ExprId,
    pub region: Vec<NodeId>,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct Observation {
    pub variable: crate::vir::VariableId,
    pub kind: String,
    pub target: String,
}

impl Graph {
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
            .chain(self.regions.iter().copied())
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
