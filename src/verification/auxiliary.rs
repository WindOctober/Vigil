//! Shared assembly of host-derived proof state. This is not a certificate API:
//! the caller must justify each definition and any temporal acceptance condition.
use std::collections::HashMap;

use crate::symbolic::formula::{BoolTerm, Formula, Term};
use crate::symbolic::logic::Logic;

pub(crate) struct Auxiliary {
    pub initial: BoolTerm,
    pub relation: BoolTerm,
    pub state: Vec<Term>,
    pub updates: HashMap<Term, Term>,
}

impl Auxiliary {
    pub fn new(f: &mut Formula) -> Self {
        Self {
            initial: f.boolean(true),
            relation: f.boolean(true),
            state: Vec::new(),
            updates: HashMap::new(),
        }
    }

    /// Deterministic definitions may be substituted into observation expressions.
    /// Relational auxiliaries must instead retain their constraints and acceptance.
    pub fn define<T: Clone + Into<Term>>(
        &mut self,
        f: &mut Formula,
        before: T,
        after: T,
        value: T,
        initial: Option<T>,
    ) {
        let (before, after, value) = (before.into(), after.into(), value.into());
        let eq = f.eq(after, value.clone());
        self.relation = f.and(self.relation.clone(), eq);
        if let Some(initial) = initial {
            let eq = f.eq(before.clone(), initial.into());
            self.initial = f.and(self.initial.clone(), eq);
        }
        self.state.push(before.clone());
        self.updates.insert(before, value);
    }

    pub fn define_logic(
        &mut self,
        f: &mut Formula,
        before: &Logic,
        after: &Logic,
        value: &Logic,
        initial: Option<&Logic>,
    ) {
        self.define(
            f,
            before.payload(),
            after.payload(),
            value.payload(),
            initial.map(Logic::payload),
        );
        self.define(
            f,
            before.special(),
            after.special(),
            value.special(),
            initial.map(Logic::special),
        );
    }
}
