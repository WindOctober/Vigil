use super::{
    Error, ModelValue, Query, Result, Status,
    query::{WireNode, WireQuery},
};
use crate::symbolic::formula::Sort;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{
    Mutex,
    atomic::{AtomicU64, Ordering},
};
mod sha256;
use sha256::Sha256;

pub(crate) fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(bytes);
    hash.finish()
}

impl Query {
    /// Hash the sliced assertion DAG. Observation-only nodes are not constraints.
    #[cfg(test)]
    pub(crate) fn assertion_digest(&self) -> [u8; 32] {
        self.assertion_dag().hash.finish()
    }

    #[cfg(test)]
    pub(crate) fn observed_digest(&self) -> Option<[u8; 32]> {
        self.digests().1
    }

    /// Compute `(assertion_digest, observed_digest)` in a single traversal.
    pub(crate) fn digests(&self) -> ([u8; 32], Option<[u8; 32]>) {
        let mut dag = self.assertion_dag();
        let assertion = dag.hash.clone().finish();
        if self.wire.observations.is_empty() {
            return (assertion, None);
        }
        dag.walk(&self.wire.observations, 0xfe);
        (assertion, Some(dag.hash.finish()))
    }

    fn assertion_dag(&self) -> CanonicalDag<'_> {
        let roots = ordered_assertions(&self.wire);
        let mut dag = CanonicalDag {
            wire: &self.wire,
            hash: Sha256::new(),
            canon: vec![u32::MAX; self.wire.nodes.len()],
            next: 0,
        };
        dag.walk(&roots, 0xff);
        dag
    }
}

fn mix(h: u64, v: u64) -> u64 {
    let mut x = h.wrapping_add(v).wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn mix_bytes(mut h: u64, bytes: &[u8]) -> u64 {
    h = mix(h, bytes.len() as u64);
    for chunk in bytes.chunks(8) {
        let mut buf = [0u8; 8];
        buf[..chunk.len()].copy_from_slice(chunk);
        h = mix(h, u64::from_le_bytes(buf));
    }
    h
}

/// Deterministically deduplicate and order top-level conjuncts in O(|V|) time.
/// The shape hash only selects the permutation; cryptographic SHA-256 over the
/// canonical DAG with exact sharing ordinals remains the cache key.
fn ordered_assertions(wire: &WireQuery) -> Vec<u32> {
    if wire.assertions.len() <= 1 {
        return wire.assertions.clone();
    }
    let mut roots = Vec::with_capacity(wire.assertions.len());
    let mut seen = HashSet::with_capacity(wire.assertions.len());
    for &id in &wire.assertions {
        if seen.insert(id) {
            roots.push(id);
        }
    }
    if roots.len() <= 1 {
        return roots;
    }
    let mut shape = vec![0u64; wire.nodes.len()];
    let mut visited = vec![false; wire.nodes.len()];
    let mut stack: Vec<(u32, bool)> = roots.iter().rev().map(|&id| (id, false)).collect();
    while let Some((id, expanded)) = stack.pop() {
        let idx = id as usize;
        if visited[idx] {
            continue;
        }
        let (sort, node) = &wire.nodes[idx];
        if !expanded {
            stack.push((id, true));
            match node {
                WireNode::App(_, args) => {
                    stack.extend(args.iter().rev().map(|a| (a.0 as u32, false)));
                }
                WireNode::Forall { variables, body } => {
                    stack.extend(variables.iter().rev().map(|&v| (v, false)));
                    stack.push((*body, false));
                }
                _ => {}
            }
            continue;
        }
        visited[idx] = true;
        let mut h = match sort {
            Sort::Bool => mix(0, 0),
            Sort::Bits(w) => mix(mix(0, 1), u64::from(*w)),
            Sort::Array { index, element } => {
                mix(mix(mix(0, 2), u64::from(*index)), u64::from(*element))
            }
        };
        h = match node {
            WireNode::Input(_) => mix(h, 10),
            WireNode::Bool(v) => mix(mix(h, 11), u64::from(*v)),
            WireNode::Bits(s) => mix_bytes(mix(h, 12), s.as_bytes()),
            WireNode::ConstArray(s) => mix_bytes(mix(h, 13), s.as_bytes()),
            WireNode::App(op, args) => {
                let mut h = mix_bytes(mix(h, 14), op.as_bytes());
                h = mix(h, args.len() as u64);
                for a in args {
                    h = mix(h, shape[a.0]);
                }
                h
            }
            WireNode::Forall { variables, body } => {
                let mut h = mix(mix(h, 15), shape[*body as usize]);
                let mut vars: Vec<u64> = variables.iter().map(|&v| shape[v as usize]).collect();
                vars.sort_unstable();
                h = mix(h, vars.len() as u64);
                for v in vars {
                    h = mix(h, v);
                }
                h
            }
        };
        shape[idx] = h;
    }
    roots.sort_by_key(|&id| shape[id as usize]);
    roots
}

/// The observation walk extends the assertion numbering, so a projection of an
/// assertion operand cannot be confused with a different or unconstrained input.
struct CanonicalDag<'a> {
    wire: &'a WireQuery,
    hash: Sha256,
    canon: Vec<u32>,
    next: u32,
}
impl CanonicalDag<'_> {
    fn walk(&mut self, roots: &[u32], separator: u8) {
        let Self {
            wire,
            hash,
            canon,
            next,
        } = self;
        let mut stack: Vec<(u32, bool)> = roots.iter().rev().map(|&id| (id, false)).collect();
        while let Some((id, expanded)) = stack.pop() {
            if canon[id as usize] != u32::MAX {
                continue;
            }
            let (sort, node) = &wire.nodes[id as usize];
            if !expanded {
                stack.push((id, true));
                match node {
                    WireNode::App(_, args) => {
                        stack.extend(args.iter().rev().map(|a| (a.0 as u32, false)))
                    }
                    WireNode::Forall { variables, body } => {
                        stack.extend(variables.iter().rev().map(|&v| (v, false)));
                        stack.push((*body, false));
                    }
                    _ => {}
                }
                continue;
            }
            canon[id as usize] = *next;
            *next += 1;
            match sort {
                Sort::Bool => hash.update(&[0]),
                Sort::Bits(w) => {
                    hash.update(&[1]);
                    hash.update(&w.to_le_bytes());
                }
                Sort::Array { index, element } => {
                    hash.update(&[2]);
                    hash.update(&index.to_le_bytes());
                    hash.update(&element.to_le_bytes());
                }
            }
            match node {
                WireNode::Input(_) => hash.update(&[10]),
                WireNode::Bool(v) => hash.update(&[11, u8::from(*v)]),
                WireNode::Bits(s) => hash.string(12, s),
                WireNode::ConstArray(s) => hash.string(13, s),
                WireNode::App(op, args) => {
                    hash.string(14, op);
                    hash.ordinals(args.iter().map(|a| canon[a.0]));
                }
                WireNode::Forall { variables, body } => {
                    hash.update(&[15]);
                    hash.update(&canon[*body as usize].to_le_bytes());
                    let mut vars: Vec<_> = variables.iter().map(|&v| canon[v as usize]).collect();
                    vars.sort_unstable();
                    vars.dedup();
                    hash.ordinals(vars.into_iter());
                }
            }
        }
        hash.update(&[separator]);
        hash.ordinals(roots.iter().map(|&r| canon[r as usize]));
    }
}

impl Sha256 {
    fn string(&mut self, tag: u8, value: &str) {
        self.update(&[tag]);
        self.update(&(value.len() as u64).to_le_bytes());
        self.update(value.as_bytes());
    }
    fn ordinals(&mut self, ids: impl ExactSizeIterator<Item = u32>) {
        self.update(&(ids.len() as u64).to_le_bytes());
        for id in ids {
            self.update(&id.to_le_bytes());
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    /// Number of definite verdicts (excludes timeout-scoped negative entries).
    pub entries: usize,
}

#[derive(Default)]
struct CacheInner {
    map: HashMap<[u8; 32], Status>,
    fifo: VecDeque<[u8; 32]>,
    unknown: HashMap<[u8; 32], u64>,
    unknown_fifo: VecDeque<[u8; 32]>,
    models: HashMap<[u8; 32], Vec<ModelValue>>,
    models_fifo: VecDeque<[u8; 32]>,
    model_bytes: usize,
}

const MAX_MODEL_CACHE_BYTES: usize = 32 * 1024 * 1024;
fn model_size_bytes(model: &[ModelValue]) -> usize {
    std::mem::size_of_val(model)
        + model
            .iter()
            .map(|v| match v {
                ModelValue::Bool(_) => 0,
                ModelValue::Bits(bits) => bits.len(),
            })
            .sum::<usize>()
}

/// Independently bounded FIFOs for verdicts, timeout-scoped misses and SAT projections.
pub struct SolverCache {
    max_entries: usize,
    inner: Mutex<CacheInner>,
    hits: AtomicU64,
    misses: AtomicU64,
}

impl Default for SolverCache {
    fn default() -> Self {
        Self::new()
    }
}

impl SolverCache {
    pub const DEFAULT_MAX_ENTRIES: usize = 16_384;
    pub fn new() -> Self {
        Self::with_capacity(Self::DEFAULT_MAX_ENTRIES)
    }
    pub fn with_capacity(max_entries: usize) -> Self {
        Self {
            max_entries,
            inner: Default::default(),
            hits: AtomicU64::new(0),
            misses: AtomicU64::new(0),
        }
    }
    pub fn stats(&self) -> CacheStats {
        let inner = self.inner.lock().unwrap();
        CacheStats {
            entries: inner.map.len(),
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
        }
    }
    #[cfg(test)]
    pub(super) fn get(&self, key: &[u8; 32]) -> Option<Status> {
        self.lookup(key, None, None).map(|(s, _)| s)
    }
    #[cfg(test)]
    pub(super) fn get_for_timeout(&self, key: &[u8; 32], timeout_ms: u64) -> Option<Status> {
        self.get_for_query(key, None, timeout_ms).map(|(s, _)| s)
    }
    pub(super) fn get_for_query(
        &self,
        key: &[u8; 32],
        observed: Option<&[u8; 32]>,
        timeout_ms: u64,
    ) -> Option<(Status, Vec<ModelValue>)> {
        self.lookup(key, observed, Some(timeout_ms))
    }
    fn lookup(
        &self,
        key: &[u8; 32],
        observed: Option<&[u8; 32]>,
        timeout: Option<u64>,
    ) -> Option<(Status, Vec<ModelValue>)> {
        let inner = self.inner.lock().unwrap();
        let definite = inner.map.get(key).copied();
        let hit = match (definite, observed) {
            (Some(Status::Unsat), _) => Some((Status::Unsat, vec![])),
            (_, Some(obs)) if let Some(model) = inner.models.get(obs) => {
                Some((Status::Sat, model.clone()))
            }
            (Some(Status::Sat), None) => Some((Status::Sat, vec![])),
            (Some(Status::Sat), Some(_)) => None,
            _ if timeout
                .is_some_and(|t| inner.unknown.get(key).is_some_and(|&bound| t <= bound)) =>
            {
                Some((Status::Unknown, vec![]))
            }
            _ => None,
        };
        let counter = if hit.is_some() {
            &self.hits
        } else {
            &self.misses
        };
        counter.fetch_add(1, Ordering::Relaxed);
        hit
    }

    pub(super) fn insert_model(&self, key: [u8; 32], mut model: Vec<ModelValue>) {
        let cap = self.max_entries.min(4096);
        let bytes = model_size_bytes(&model);
        if cap == 0 || bytes > MAX_MODEL_CACHE_BYTES {
            return;
        }
        for value in &mut model {
            if let ModelValue::Bits(bits) = value {
                bits.shrink_to_fit();
            }
        }
        let model = model.into_boxed_slice().into_vec();
        let mut inner = self.inner.lock().unwrap();
        if let Some(old) = inner.models.insert(key, model) {
            inner.model_bytes -= model_size_bytes(&old);
        } else {
            inner.models_fifo.push_back(key);
        }
        inner.model_bytes += bytes;
        while inner.models.len() > cap || inner.model_bytes > MAX_MODEL_CACHE_BYTES {
            let oldest = inner.models_fifo.pop_front().unwrap();
            let old = inner.models.remove(&oldest).unwrap();
            inner.model_bytes -= model_size_bytes(&old);
        }
    }
    pub(super) fn insert_unknown(&self, key: [u8; 32], timeout_ms: u64) {
        let mut inner = self.inner.lock().unwrap();
        if self.max_entries == 0 || inner.map.contains_key(&key) {
            return;
        }
        if let Some(prev) = inner.unknown.get_mut(&key) {
            *prev = (*prev).max(timeout_ms);
            return;
        }
        if inner.unknown.len() >= self.max_entries {
            let oldest = inner.unknown_fifo.pop_front().unwrap();
            inner.unknown.remove(&oldest);
        }
        inner.unknown_fifo.push_back(key);
        inner.unknown.insert(key, timeout_ms);
    }
    pub(super) fn insert(&self, key: [u8; 32], status: Status) -> Result<()> {
        if self.max_entries == 0 || !status.is_definite() {
            return Ok(());
        }
        let mut inner = self.inner.lock().unwrap();
        if inner.unknown.remove(&key).is_some() {
            inner.unknown_fifo.retain(|k| k != &key);
        }
        if let Some(&existing) = inner.map.get(&key) {
            if existing != status {
                return Err(Error(
                    "solver disagreement: cached verdict contradicts new definite answer".into(),
                ));
            }
            return Ok(());
        }
        if inner.map.len() >= self.max_entries {
            let oldest = inner.fifo.pop_front().unwrap();
            inner.map.remove(&oldest);
        }
        inner.fifo.push_back(key);
        inner.map.insert(key, status);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
