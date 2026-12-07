use super::{Error, MAX_BIT_WIDTH, Result, native::ffi};
use crate::symbolic::formula::{BoolTerm, Node, Sort, Term, reachable};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
mod cone;
mod inspection;
pub(crate) mod path;

/// A reference local to one serialized query, never an in-memory expression handle.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub(crate) struct WireTerm(pub usize);

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) enum WireNode {
    Input(String),
    Bool(bool),
    Bits(String),
    ConstArray(String),
    App(String, Vec<WireTerm>),
    Forall { variables: Vec<u32>, body: u32 },
}

/// Owned reachable DAG. Model values follow the observation order supplied here.
#[derive(Clone, Debug)]
pub struct Query {
    pub(crate) wire: WireQuery,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct WireQuery {
    pub nodes: Vec<(Sort, WireNode)>,
    pub assertions: Vec<u32>,
    pub observations: Vec<u32>,
}

const DEFAULT_MAX_QUERY_NODES: usize = 4_000_000;
const MIN_MAX_QUERY_NODES: usize = 100_000;
const HARD_MAX_QUERY_NODES: usize = 16_000_000;

fn max_query_nodes() -> usize {
    static LIMIT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("VIGIL_MAX_QUERY_NODES")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .map(|n| n.clamp(MIN_MAX_QUERY_NODES, HARD_MAX_QUERY_NODES))
            .unwrap_or(DEFAULT_MAX_QUERY_NODES)
    })
}

impl Query {
    /// Number of reachable nodes sent to the backend, after exact slicing.
    pub fn node_count(&self) -> usize {
        self.wire.nodes.len()
    }

    /// Exact cone-sliced assertions without building or encoding a wire query.
    pub(crate) fn slice_assertions(assertions: &[BoolTerm]) -> Result<Vec<BoolTerm>> {
        if BoolTerm::contradictory(assertions) {
            return Ok(vec![
                crate::symbolic::formula::Formula::default().boolean(false),
            ]);
        }
        cone::slice(assertions, &[])
    }

    /// Is there an admitted entry for which *every* assignment to the
    /// round-local symbols fails? Only `shared` inputs cross the binder.
    pub(crate) fn missing_extension(
        entry: &BoolTerm,
        failed_round: &BoolTerm,
        shared: &[Term],
    ) -> Result<Self> {
        Self::missing_extension_observed(entry, failed_round, shared, &[])
    }

    pub(crate) fn missing_extension_observed(
        entry: &BoolTerm,
        failed_round: &BoolTerm,
        shared: &[Term],
        observations: &[Term],
    ) -> Result<Self> {
        Self::validate_observations(observations)?;
        // Bool and bit-vector sorts have nonempty domains, so forall x. false
        // is false. Do not combine free and bound roots under other rewrites.
        if entry.is_false() || failed_round.is_false() {
            return Ok(Self::constant_false());
        }
        fn inputs(root: &BoolTerm) -> impl Iterator<Item = &Term> {
            reachable(std::slice::from_ref(root.as_ref()))
                .into_iter()
                .filter(|t| matches!(t.node(), Node::Input(_)))
        }
        let shared_set: HashSet<_> = shared.iter().collect();
        let entry_inputs: HashSet<_> = inputs(entry).collect();
        let mut protected = shared.to_vec();
        protected.extend(
            inputs(failed_round)
                .filter(|t| entry_inputs.contains(t) && !shared_set.contains(t))
                .cloned(),
        );
        // `forall L. !extension(S, L)` is equivalent to `!(exists L. extension(S, L))`,
        // so exact existential slicing of `extension` preserving `protected` is exact.
        let failed_sliced = match failed_round.as_ref().node() {
            Node::App(op, args)
                if op == "not" && args.len() == 1 && args[0].sort() == Sort::Bool =>
            {
                let inner = BoolTerm::try_from(args[0].clone()).unwrap();
                let sliced_inner = cone::slice(&[inner], &protected)?;
                if BoolTerm::contradictory(&sliced_inner) {
                    // `extension` is UNSAT for all assignments => `forall L. true`.
                    crate::symbolic::formula::Formula::default().boolean(true)
                } else if sliced_inner.is_empty() {
                    // `extension` is identically true => `forall L. false` = false.
                    return Ok(Self::constant_false());
                } else {
                    let mut f = crate::symbolic::formula::Formula::default();
                    let mut conj = sliced_inner[0].clone();
                    for clause in &sliced_inner[1..] {
                        conj = f.and(conj, clause.clone());
                    }
                    f.not(conj)
                }
            }
            _ => failed_round.clone(),
        };
        if failed_sliced.is_false() {
            return Ok(Self::constant_false());
        }
        let live_inputs: Vec<_> = inputs(&failed_sliced).collect();
        let live: HashSet<_> = live_inputs.iter().copied().collect();
        if !observations.is_empty()
            && reachable(observations)
                .iter()
                .any(|t| live.contains(t) && !shared_set.contains(t))
        {
            return Err(Error("observation references a round-local input".into()));
        }
        // A model projection is a use in the entry only. It must neither
        // enlarge the extension cone nor capture a universally bound local.
        protected.retain(|t| live.contains(t));
        protected.extend_from_slice(observations);
        let entry_sliced = cone::slice(std::slice::from_ref(entry), &protected)?;
        if BoolTerm::contradictory(&entry_sliced) {
            return Ok(Self::constant_false());
        }
        let mut encode_obs: Vec<_> = live_inputs
            .into_iter()
            .filter(|t| !shared_set.contains(t))
            .cloned()
            .collect();
        // Keep entry conjuncts separate from the universally quantified root (last).
        let mut roots = entry_sliced;
        let n = encode_obs.len();
        roots.push(failed_sliced);
        encode_obs.extend_from_slice(observations);
        let mut q = Self::encode(&roots, &encode_obs)?;
        if n != 0 {
            let observed = q.wire.observations.split_off(n);
            let variables = std::mem::replace(&mut q.wire.observations, observed);
            let last = q.wire.assertions.len() - 1;
            let body = q.wire.assertions[last];
            q.wire.assertions[last] = q.wire.nodes.len() as u32;
            q.wire
                .nodes
                .push((Sort::Bool, WireNode::Forall { variables, body }));
        }
        q.wire.validate_structure()?;
        Ok(q)
    }

    fn validate_observations(observations: &[Term]) -> Result<()> {
        if observations
            .iter()
            .any(|t| matches!(t.sort(), Sort::Array { .. }))
        {
            return Err(Error("invalid observation".into()));
        }
        Ok(())
    }

    pub fn new(assertions: &[BoolTerm], observations: &[Term]) -> Result<Self> {
        Self::validate_observations(observations)?;
        // Assertions are implicit conjuncts. Inspect their roots before walking
        // the transition DAG or preparing model observations.
        if BoolTerm::contradictory(assertions) {
            return Ok(Self::constant_false());
        }
        let roots = cone::slice(assertions, observations)?;
        let q = Self::encode(&roots, observations)?;
        q.wire.validate_structure()?;
        Ok(q)
    }

    /// Model-producing rank query with the same assertion cone as a decision.
    pub(crate) fn projected(assertions: &[BoolTerm], observations: &[Term]) -> Result<Self> {
        Self::validate_observations(observations)?;
        if BoolTerm::contradictory(assertions) {
            return Ok(Self::constant_false());
        }
        let (roots, terms) = cone::project(assertions, observations)?;
        let q = Self::encode(&roots, &terms)?;
        q.wire.validate_structure()?;
        Ok(q)
    }

    fn constant_false() -> Self {
        Self {
            wire: WireQuery {
                nodes: vec![(Sort::Bool, WireNode::Bool(false))],
                assertions: vec![0],
                observations: vec![],
            },
        }
    }

    pub(super) fn is_false(&self) -> bool {
        self.wire.assertions == [0]
            && matches!(
                self.wire.nodes.as_slice(),
                [(Sort::Bool, WireNode::Bool(false))]
            )
    }

    fn encode(assertions: &[BoolTerm], observations: &[Term]) -> Result<Self> {
        let mut remap = HashMap::new();
        let mut nodes = Vec::new();
        let mut symbols = HashMap::new();
        let mut pending: Vec<_> = assertions
            .iter()
            .map(AsRef::as_ref)
            .chain(observations)
            .rev()
            .map(|term| (term, false))
            .collect();
        while let Some((term, expanded)) = pending.pop() {
            if remap.contains_key(term) {
                continue;
            }
            if !expanded {
                pending.push((term, true));
                if let Node::App(_, args) = term.node() {
                    pending.extend(args.iter().rev().map(|term| (term, false)));
                }
                continue;
            }
            if nodes.len() >= max_query_nodes() {
                return Err(Error("query node limit exceeded".into()));
            }
            let sort = term.sort();
            let node = match term.node() {
                Node::Input(name) => {
                    if symbols
                        .insert((term.namespace(), name.clone()), sort)
                        .is_some()
                    {
                        return Err(Error("input symbol has inconsistent sorts".into()));
                    }
                    if name.is_empty()
                        || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                    {
                        return Err(Error("invalid input symbol".into()));
                    }
                    // Query-local names preserve distinct symbols from independent formulas.
                    WireNode::Input(format!("v{}_{}", nodes.len(), name))
                }
                Node::Bool(value) => WireNode::Bool(*value),
                Node::ConstArray(value) => WireNode::ConstArray(value.clone()),
                Node::Bits(value) => WireNode::Bits(value.clone()),
                Node::App(op, args) => WireNode::App(
                    op.clone(),
                    args.iter().map(|arg| WireTerm(remap[arg])).collect(),
                ),
            };
            remap.insert(term, nodes.len());
            nodes.push((sort, node));
        }
        let id = |t: &Term| -> Result<u32> {
            u32::try_from(remap[t]).map_err(|_| Error("query too large".into()))
        };
        let wire = WireQuery {
            nodes,
            assertions: assertions
                .iter()
                .map(|t| id(t.as_ref()))
                .collect::<Result<_>>()?,
            observations: observations.iter().map(id).collect::<Result<_>>()?,
        };
        Ok(Self { wire })
    }
}

pub(crate) fn operation(name: &str) -> Result<(ffi::Op, Vec<u32>)> {
    use ffi::Op;
    let simple = match name {
        "select" => Op::Select,
        "store" => Op::Store,
        "not" => Op::Not,
        "and" => Op::And,
        "or" => Op::Or,
        "=" => Op::Equal,
        "ite" => Op::Ite,
        "bvnot" => Op::BvNot,
        "bvneg" => Op::BvNeg,
        "bvand" => Op::BvAnd,
        "bvor" => Op::BvOr,
        "bvxor" => Op::BvXor,
        "bvadd" => Op::Add,
        "bvsub" => Op::Sub,
        "bvmul" => Op::Mul,
        "bvudiv" => Op::Udiv,
        "bvsdiv" => Op::Sdiv,
        "bvurem" => Op::Urem,
        "bvsrem" => Op::Srem,
        "bvshl" => Op::Shl,
        "bvlshr" => Op::Lshr,
        "bvashr" => Op::Ashr,
        "bvult" => Op::Ult,
        "bvule" => Op::Ule,
        "bvugt" => Op::Ugt,
        "bvuge" => Op::Uge,
        "bvslt" => Op::Slt,
        "bvsle" => Op::Sle,
        "bvsgt" => Op::Sgt,
        "bvsge" => Op::Sge,
        "concat" => Op::Concat,
        _ => {
            let text = name
                .strip_prefix("(_ ")
                .and_then(|s| s.strip_suffix(')'))
                .ok_or_else(|| Error(format!("unsupported formula operator {name}")))?;
            let mut parts = text.split_whitespace();
            let op = match parts.next() {
                Some("extract") => Op::Extract,
                Some("zero_extend") => Op::ZeroExtend,
                Some("sign_extend") => Op::SignExtend,
                _ => return Err(Error("unsupported indexed operator".into())),
            };
            let indices = parts
                .map(|p| {
                    p.parse::<u32>()
                        .map_err(|_| Error("invalid operator index".into()))
                })
                .collect::<Result<Vec<_>>>()?;
            if indices.len() != if op == Op::Extract { 2 } else { 1 } {
                return Err(Error("invalid operator index count".into()));
            }
            return Ok((op, indices));
        }
    };
    Ok((simple, vec![]))
}

fn width(sort: Sort) -> Result<u32> {
    match sort {
        Sort::Bool => Ok(0),
        Sort::Array {
            index: 1..=MAX_BIT_WIDTH,
            element: w @ 1..=MAX_BIT_WIDTH,
        }
        | Sort::Bits(w @ 1..=MAX_BIT_WIDTH) => Ok(w),
        _ => Err(Error("invalid bit width".into())),
    }
}

fn check_app(op: ffi::Op, indices: &[u32], args: &[Sort], result: Sort) -> Result<()> {
    use ffi::Op;
    let bit_width = |s| match s {
        Sort::Bits(w) => Ok(w),
        _ => Err(Error("bit-vector operand required".into())),
    };
    let expected = match (op, args) {
        (Op::Select, [Sort::Array { index, element }, Sort::Bits(k)]) if k == index => {
            Sort::Bits(*element)
        }
        (
            Op::Store,
            [
                a @ Sort::Array { index, element },
                Sort::Bits(k),
                Sort::Bits(w),
            ],
        ) if k == index && w == element => *a,
        (Op::Not, [Sort::Bool]) | (Op::And | Op::Or, [Sort::Bool, Sort::Bool]) => Sort::Bool,
        (Op::Equal, [a, b]) if a == b => Sort::Bool,
        (Op::Ite, [Sort::Bool, a, b]) if a == b => *a,
        (Op::Extract, [a]) if indices[0] < bit_width(*a)? && indices[1] <= indices[0] => {
            Sort::Bits(indices[0] - indices[1] + 1)
        }
        (Op::SignExtend | Op::ZeroExtend, [a]) => Sort::Bits(
            bit_width(*a)?
                .checked_add(indices[0])
                .ok_or_else(|| Error("extension overflow".into()))?,
        ),
        (Op::Concat, [a, b]) => Sort::Bits(
            bit_width(*a)?
                .checked_add(bit_width(*b)?)
                .ok_or_else(|| Error("concatenation overflow".into()))?,
        ),
        (Op::BvNot | Op::BvNeg, [a @ Sort::Bits(_)]) => *a,
        (
            Op::Ult | Op::Ule | Op::Ugt | Op::Uge | Op::Slt | Op::Sle | Op::Sgt | Op::Sge,
            [a @ Sort::Bits(_), b],
        ) if a == b => Sort::Bool,
        (
            Op::BvAnd
            | Op::BvOr
            | Op::BvXor
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Udiv
            | Op::Sdiv
            | Op::Urem
            | Op::Srem
            | Op::Shl
            | Op::Lshr
            | Op::Ashr,
            [a @ Sort::Bits(_), b],
        ) if a == b => *a,
        _ => return Err(Error("invalid operator operands".into())),
    };
    if result != expected {
        return Err(Error("operator result sort mismatch".into()));
    }
    Ok(())
}

/// Use the same operator contract even for definitions omitted from the wire DAG.
fn validate_dropped(t: &Term) -> Result<()> {
    width(t.sort())?;
    if let Node::App(name, args) = t.node() {
        let (op, indices) = operation(name)?;
        validate_args(op, &indices, args, Term::sort, t.sort())?;
    }
    Ok(())
}

pub(crate) fn validate_args<T>(
    op: ffi::Op,
    indices: &[u32],
    args: &[T],
    sort: impl Fn(&T) -> Sort,
    result: Sort,
) -> Result<()> {
    let mut sorts = [Sort::Bool; 3];
    let used = sorts
        .get_mut(..args.len())
        .ok_or_else(|| Error("invalid operator arity".into()))?;
    for (dst, arg) in used.iter_mut().zip(args) {
        *dst = sort(arg);
    }
    check_app(op, indices, used, result)
}

impl WireQuery {
    pub fn validate_structure(&self) -> Result<()> {
        self.validate_inner(false).map(|_| ())
    }

    pub fn validate(&self) -> Result<Vec<ffi::Node>> {
        self.validate_inner(true)
    }

    fn validate_inner(&self, materialize: bool) -> Result<Vec<ffi::Node>> {
        use ffi::Op;
        if self.nodes.len() > max_query_nodes() {
            return Err(Error("query node limit exceeded".into()));
        }
        let mut native = Vec::with_capacity(if materialize { self.nodes.len() } else { 0 });
        let mut inputs = HashMap::new();
        for (id, (sort, node)) in self.nodes.iter().enumerate() {
            let width = width(*sort)?;
            let index_width = match sort {
                Sort::Array { index, .. } => *index,
                _ => 0,
            };
            match node {
                WireNode::Forall { variables, body } => {
                    if *sort != Sort::Bool
                        || *body as usize >= id
                        || self.nodes[*body as usize].0 != Sort::Bool
                        || variables.is_empty()
                        || variables.iter().any(|&v| {
                            v as usize >= id
                                || !matches!(self.nodes[v as usize].1, WireNode::Input(_))
                        })
                        || variables
                            .iter()
                            .collect::<std::collections::HashSet<_>>()
                            .len()
                            != variables.len()
                    {
                        return Err(Error("invalid universal binder".into()));
                    }
                    if materialize {
                        let mut args = Vec::with_capacity(1 + variables.len());
                        args.push(*body);
                        args.extend(variables);
                        native.push(ffi::Node {
                            op: Op::Forall,
                            width,
                            index_width,
                            text: String::new(),
                            args,
                            indices: vec![],
                        });
                    }
                }
                WireNode::Input(name) => {
                    if name.is_empty()
                        || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                    {
                        return Err(Error("invalid input symbol".into()));
                    }
                    if inputs.insert(name, *sort).is_some() {
                        return Err(Error("duplicate input symbol".into()));
                    }
                    if materialize {
                        native.push(ffi::Node {
                            op: Op::Input,
                            width,
                            index_width,
                            text: name.clone(),
                            args: vec![],
                            indices: vec![],
                        });
                    }
                }
                WireNode::Bool(v) if *sort == Sort::Bool => {
                    if materialize {
                        native.push(ffi::Node {
                            op: Op::Bool,
                            width,
                            index_width,
                            text: v.to_string(),
                            args: vec![],
                            indices: vec![],
                        });
                    }
                }
                WireNode::Bits(v) | WireNode::ConstArray(v)
                    if width > 0
                        && (matches!(node, WireNode::ConstArray(_)) == (index_width > 0))
                        && v.len() == width as usize
                        && v.bytes().all(|b| b == b'0' || b == b'1') =>
                {
                    if materialize {
                        native.push(ffi::Node {
                            op: if index_width > 0 {
                                Op::ConstArray
                            } else {
                                Op::Bits
                            },
                            width,
                            index_width,
                            text: v.clone(),
                            args: vec![],
                            indices: vec![],
                        });
                    }
                }
                WireNode::App(name, args) => {
                    let (op, indices) = operation(name)?;
                    if args.iter().any(|a| a.0 >= id) {
                        return Err(Error("invalid operator arity or DAG reference".into()));
                    }
                    validate_args(op, &indices, args, |a| self.nodes[a.0].0, *sort)?;
                    if materialize {
                        native.push(ffi::Node {
                            op,
                            width,
                            index_width,
                            text: String::new(),
                            args: args.iter().map(|t| t.0 as u32).collect(),
                            indices,
                        });
                    }
                }
                _ => return Err(Error("invalid formula literal".into())),
            }
        }
        for &id in &self.assertions {
            if self.nodes.get(id as usize).map(|n| n.0) != Some(Sort::Bool) {
                return Err(Error("assertion is not a Boolean formula".into()));
            }
        }
        if self.observations.iter().any(|&id| {
            !matches!(
                self.nodes.get(id as usize),
                Some((Sort::Bool | Sort::Bits(_), _))
            )
        }) {
            return Err(Error("invalid observation".into()));
        }
        Ok(native)
    }
}
