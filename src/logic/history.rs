//! Deterministic monitor state shared by logical reductions and RTL consumers.
use super::ltl::Ltl;
use super::reduction::{CheckedDomain, evaluate};
use crate::symbolic::auxiliary::Auxiliary;
use crate::symbolic::formula::{BoolTerm, Formula, Term};
use std::collections::{BTreeMap, HashMap};

pub struct Extension {
    pub initial: BoolTerm,
    pub relation: BoolTerm,
    pub current: BTreeMap<String, BoolTerm>,
    pub next: BTreeMap<String, BoolTerm>,
    pub updates: HashMap<Term, Term>,
}

impl CheckedDomain {
    /// Build a unique lift of a sample word. `sample` is supplied by the trusted
    /// clock adapter; AP values are evaluated BEFORE the sampling event's RTL
    /// updates. Histories hold on every non-sampling step. Their initial values
    /// refer to the property's trace origin, not an arbitrary point after reset.
    ///
    /// The host supplies fresh current/next variables so that its shared state
    /// allocator, rather than agent-chosen names, controls symbol identity.
    pub fn extend(
        &self,
        f: &mut Formula,
        atoms: &BTreeMap<String, BoolTerm>,
        sample: BoolTerm,
        slots: &BTreeMap<String, (BoolTerm, BoolTerm)>,
    ) -> Result<Extension, String> {
        let live: Vec<_> = self
            .histories
            .iter()
            .chain(self.folded.iter().filter(|h| slots.contains_key(&h.name)))
            .collect();
        if atoms
            .keys()
            .cloned()
            .collect::<std::collections::BTreeSet<_>>()
            != *self.atoms()
            || slots.len() != live.len()
        {
            return Err(
                "history extension requires the complete checked AP and history binding".into(),
            );
        }
        let mut current = BTreeMap::new();
        let mut next = BTreeMap::new();
        for h in &live {
            let (before, after) = slots
                .get(&h.name)
                .ok_or_else(|| format!("unbound history {}", h.name))?;
            current.insert(h.name.clone(), before.clone());
            next.insert(h.name.clone(), after.clone());
        }
        let mut auxiliary = Auxiliary::new(f);
        for h in live {
            let value = evaluate(&h.update, f, &|n| current.get(n).or_else(|| atoms.get(n)))?;
            let value = f.ite(sample.clone(), value, current[&h.name].clone());
            let initial = f.boolean(h.initial);
            auxiliary.define(
                f,
                current[&h.name].clone(),
                next[&h.name].clone(),
                value,
                Some(initial),
            );
        }
        Ok(Extension {
            initial: auxiliary.initial,
            relation: auxiliary.relation,
            current,
            next,
            updates: auxiliary.updates,
        })
    }

    /// Instantiate a checked plan predicate over the extended current state.
    pub fn predicate(
        &self,
        predicate: &Ltl,
        f: &mut Formula,
        atoms: &BTreeMap<String, BoolTerm>,
        extension: &Extension,
    ) -> Result<BoolTerm, String> {
        evaluate(predicate, f, &|n| {
            extension.current.get(n).or_else(|| atoms.get(n))
        })
    }
}
