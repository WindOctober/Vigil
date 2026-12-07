use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::vir::{Design, ScopeId, SignalId, VariableId, VariableLifetime, VirType};

use super::{Result, SymbolicError, Value};

/// Module signals and static local storage have distinct declaration identities.
/// Automatic variables require invocation-specific storage, not this global map.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum StorageId {
    Signal(SignalId),
    Variable(VariableId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Symbol {
    snapshot: u64,
    storage: StorageId,
}

impl Symbol {
    pub fn snapshot(self) -> u64 {
        self.snapshot
    }

    pub fn storage(self) -> StorageId {
        self.storage
    }
}

/// An arbitrary typed valuation. Nets and combinational signals are placeholders
/// until driver equations are added; this is not a concrete transition system.
/// Cloning preserves symbols; constructing another state allocates fresh symbols.
#[derive(Clone, Debug)]
pub struct State<'design> {
    design: &'design Design,
    values: BTreeMap<StorageId, Value>,
}

impl<'design> State<'design> {
    pub fn arbitrary(design: &'design Design) -> Result<Self> {
        static NEXT_SNAPSHOT: AtomicU64 = AtomicU64::new(0);
        let snapshot = NEXT_SNAPSHOT
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
                value.checked_add(1)
            })
            .map_err(|_| SymbolicError("symbolic snapshot identity exhausted".into()))?;
        let mut state = Self {
            design,
            values: BTreeMap::new(),
        };
        for signal in design.signals() {
            state.allocate(snapshot, StorageId::Signal(signal.id), &signal.ty)?;
        }
        for variable in design.variables() {
            if variable.lifetime == VariableLifetime::Static
                && !design.static_slots.contains_key(&variable.id)
                && !design.call_scratch.contains(&variable.id)
            {
                state.allocate(snapshot, StorageId::Variable(variable.id), &variable.ty)?;
            }
        }
        Ok(state)
    }

    fn allocate(&mut self, snapshot: u64, storage: StorageId, ty: &VirType) -> Result<()> {
        self.values
            .insert(storage, Value::symbol(ty, Symbol { snapshot, storage })?);
        Ok(())
    }

    pub fn design(&self) -> &'design Design {
        self.design
    }

    pub fn values(&self) -> &BTreeMap<StorageId, Value> {
        &self.values
    }

    pub fn get(&self, storage: StorageId) -> Result<&Value> {
        let storage = match storage {
            StorageId::Variable(id) => self
                .design
                .static_slots
                .get(&id)
                .copied()
                .map(StorageId::Signal)
                .unwrap_or(storage),
            _ => storage,
        };
        self.values.get(&storage).ok_or_else(|| {
            SymbolicError(format!(
                "no persistent storage for {storage:?}; automatic locals require an activation"
            ))
        })
    }

    /// Resolve an exact elaborated signal path; never select an arbitrary match.
    pub fn resolve_signal(&self, path: &str) -> Result<SignalId> {
        let mut matches = self
            .design
            .signals()
            .iter()
            .filter(|signal| qualified_name(self.design, signal.scope, &signal.name) == path);
        let signal = matches
            .next()
            .ok_or_else(|| SymbolicError(format!("unknown elaborated signal {path:?}")))?;
        if matches.next().is_some() {
            return Err(SymbolicError(format!(
                "ambiguous elaborated signal {path:?}; use its VIR identity"
            )));
        }
        Ok(signal.id)
    }
}

pub(crate) fn qualified_name(design: &Design, mut scope: ScopeId, name: &str) -> String {
    let mut segments = vec![name];
    loop {
        let current = design.scope(scope);
        if !current.name.is_empty() {
            segments.push(&current.name);
        }
        match current.parent {
            Some(parent) => scope = parent,
            None => break,
        }
    }
    segments.reverse();
    segments.join(".")
}
