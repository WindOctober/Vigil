//! Local order obligations shared by proof and witness rules.
//! An order comparison alone is not a liveness proof: its domain and recurrence
//! justification belong to the rule using it.
use crate::solver::{Error, Result};
use crate::symbolic::formula::{BoolTerm, Formula};
use crate::symbolic::logic::Logic;

pub(crate) struct RankOrder {
    pub known_before: BoolTerm,
    pub known_after: BoolTerm,
    pub nonincreasing: BoolTerm,
    pub decreasing: BoolTerm,
}

impl RankOrder {
    pub fn new(f: &mut Formula, before: &Logic, after: &Logic) -> Result<Self> {
        if before.signed() || after.signed() || before.width() != after.width() {
            return Err(Error(
                "compared rank expressions require equal unsigned widths".into(),
            ));
        }
        Ok(Self {
            known_before: f.is_known(before.clone()),
            known_after: f.is_known(after.clone()),
            nonincreasing: f.bv_compare("bvule", after.payload(), before.payload()),
            decreasing: f.bv_compare("bvult", after.payload(), before.payload()),
        })
    }

    pub fn holds(&self, f: &mut Formula, strict: BoolTerm) -> BoolTerm {
        let known = f.and(self.known_before.clone(), self.known_after.clone());
        let ordered = f.ite(strict, self.decreasing.clone(), self.nonincreasing.clone());
        f.and(known, ordered)
    }
}
