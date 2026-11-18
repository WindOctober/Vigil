use super::{Error, Result, native::ffi};
use crate::symbolic::formula::{BoolTerm, Node, Sort, Term, reachable};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// A reference local to one serialized query, never an in-memory expression handle.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub(crate) struct WireTerm(pub usize);

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) enum WireNode {
    Input(String),
    Bool(bool),
    Bits(String),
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

impl Query {
    /// Is there an admitted entry for which *every* assignment to the
    /// round-local symbols fails? Only `shared` inputs cross the binder.
    pub(crate) fn missing_extension(
        entry: &BoolTerm,
        failed_round: &BoolTerm,
        shared: &[Term],
    ) -> Result<Self> {
        let shared: std::collections::HashSet<_> = shared.iter().collect();
        let locals: Vec<_> = reachable(std::slice::from_ref(failed_round.as_ref()))
            .into_iter()
            .filter(|t| matches!(t.node(), Node::Input(_)) && !shared.contains(t))
            .cloned()
            .collect();
        let mut q = Self::new(&[entry.clone(), failed_round.clone()], &locals)?;
        if !locals.is_empty() {
            let variables = std::mem::take(&mut q.wire.observations);
            let body = q.wire.assertions[1];
            q.wire.assertions[1] = q.wire.nodes.len() as u32;
            q.wire
                .nodes
                .push((Sort::Bool, WireNode::Forall { variables, body }));
        }
        q.wire.validate()?;
        Ok(q)
    }

    pub fn new(assertions: &[BoolTerm], observations: &[Term]) -> Result<Self> {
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
            if nodes.len() >= 1_000_000 {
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
        wire.validate()?;
        Ok(Self { wire })
    }
}

fn operation(name: &str) -> Result<(ffi::Op, Vec<u32>)> {
    use ffi::Op;
    let simple = match name {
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

impl WireQuery {
    pub fn validate(&self) -> Result<Vec<ffi::Node>> {
        use ffi::Op;
        if self.nodes.len() > 1_000_000 {
            return Err(Error("query node limit exceeded".into()));
        }
        let mut native = Vec::with_capacity(self.nodes.len());
        let mut inputs = HashMap::new();
        for (id, (sort, node)) in self.nodes.iter().enumerate() {
            let width = match sort {
                Sort::Bool => 0,
                Sort::Bits(w) if *w > 0 && *w <= 16_777_216 => *w,
                _ => return Err(Error("invalid bit width".into())),
            };
            let mut n = ffi::Node {
                op: Op::Input,
                width,
                text: String::new(),
                args: vec![],
                indices: vec![],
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
                    n.op = Op::Forall;
                    n.args.push(*body);
                    n.args.extend(variables);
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
                    n.text = name.clone();
                }
                WireNode::Bool(v) if *sort == Sort::Bool => {
                    n.op = Op::Bool;
                    n.text = v.to_string();
                }
                WireNode::Bits(v)
                    if width > 0
                        && v.len() == width as usize
                        && v.bytes().all(|b| b == b'0' || b == b'1') =>
                {
                    n.op = Op::Bits;
                    n.text = v.clone();
                }
                WireNode::App(name, args) => {
                    let (op, indices) = operation(name)?;
                    let arity = match op {
                        Op::Not
                        | Op::BvNot
                        | Op::BvNeg
                        | Op::Extract
                        | Op::SignExtend
                        | Op::ZeroExtend => 1,
                        Op::Ite => 3,
                        _ => 2,
                    };
                    if args.len() != arity || args.iter().any(|a| a.0 >= id) {
                        return Err(Error("invalid operator arity or DAG reference".into()));
                    }
                    let a = self.nodes[args[0].0].0;
                    let b = args.get(1).map(|arg| self.nodes[arg.0].0);
                    let bit_width = |s| {
                        if let Sort::Bits(w) = s {
                            Ok(w)
                        } else {
                            Err(Error("bit-vector operand required".into()))
                        }
                    };
                    let expected = match op {
                        Op::Not | Op::And | Op::Or => {
                            if a != Sort::Bool || b.is_some_and(|b| b != Sort::Bool) {
                                return Err(Error("Boolean operand required".into()));
                            }
                            Sort::Bool
                        }
                        Op::Equal => {
                            if Some(a) != b {
                                return Err(Error("equality sort mismatch".into()));
                            }
                            Sort::Bool
                        }
                        Op::Ite => {
                            if a != Sort::Bool || b != Some(self.nodes[args[2].0].0) {
                                return Err(Error("ITE sort mismatch".into()));
                            }
                            b.unwrap()
                        }
                        Op::Extract => {
                            let w = bit_width(a)?;
                            if indices[0] >= w || indices[1] > indices[0] {
                                return Err(Error("invalid extraction range".into()));
                            }
                            Sort::Bits(indices[0] - indices[1] + 1)
                        }
                        Op::SignExtend | Op::ZeroExtend => Sort::Bits(
                            bit_width(a)?
                                .checked_add(indices[0])
                                .ok_or_else(|| Error("extension overflow".into()))?,
                        ),
                        Op::Concat => Sort::Bits(
                            bit_width(a)?
                                .checked_add(bit_width(b.unwrap())?)
                                .ok_or_else(|| Error("concatenation overflow".into()))?,
                        ),
                        _ => {
                            bit_width(a)?;
                            if b.is_some_and(|b| b != a) {
                                return Err(Error("bit-vector operand sort mismatch".into()));
                            }
                            if matches!(
                                op,
                                Op::Ult
                                    | Op::Ule
                                    | Op::Ugt
                                    | Op::Uge
                                    | Op::Slt
                                    | Op::Sle
                                    | Op::Sgt
                                    | Op::Sge
                            ) {
                                Sort::Bool
                            } else {
                                a
                            }
                        }
                    };
                    if expected != *sort {
                        return Err(Error("operator result sort mismatch".into()));
                    }
                    n.op = op;
                    n.indices = indices;
                    n.args = args.iter().map(|t| t.0 as u32).collect();
                }
                _ => return Err(Error("invalid formula literal".into())),
            }
            native.push(n);
        }
        for &id in &self.assertions {
            if self.nodes.get(id as usize).map(|n| n.0) != Some(Sort::Bool) {
                return Err(Error("assertion is not a Boolean formula".into()));
            }
        }
        if self
            .observations
            .iter()
            .any(|&id| id as usize >= self.nodes.len())
        {
            return Err(Error("invalid observation".into()));
        }
        Ok(native)
    }
}
