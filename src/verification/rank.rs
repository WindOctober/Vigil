//! Local order obligations shared by proof and witness rules.
//! An order comparison alone is not a liveness proof: its domain and recurrence
//! justification belong to the rule using it.
use crate::solver::{Error, Result};
use crate::symbolic::formula::{BoolTerm, Formula, Sort};
use crate::symbolic::logic::Logic;

pub struct RankOrder {
    pub known_before: BoolTerm,
    pub known_after: BoolTerm,
    pub equal: BoolTerm,
    pub nonincreasing: BoolTerm,
    pub decreasing: BoolTerm,
}

impl RankOrder {
    pub fn new(f: &mut Formula, before: &Logic, after: &Logic) -> Result<Self> {
        Self::lexicographic(f, &[(before, after)])
    }

    pub fn lexicographic(f: &mut Formula, components: &[(&Logic, &Logic)]) -> Result<Self> {
        let Some((&(before, after), prefix)) = components.split_last() else {
            return Err(Error("rank requires at least one component".into()));
        };
        let is_unsigned_bv = |v: &Logic| {
            let expected = Sort::Bits(v.width());
            !v.signed()
                && v.width() > 0
                && v.payload().sort() == expected
                && v.special().sort() == expected
        };
        if components
            .iter()
            .any(|(a, b)| !is_unsigned_bv(a) || !is_unsigned_bv(b) || a.width() != b.width())
        {
            return Err(Error(
                "compared rank expressions require equal unsigned bit-vector widths".into(),
            ));
        }
        let mut order = Self {
            known_before: f.is_known(before.clone()),
            known_after: f.is_known(after.clone()),
            equal: f.eq(after.payload(), before.payload()),
            nonincreasing: f.bv_compare("bvule", after.payload(), before.payload()),
            decreasing: f.bv_compare("bvult", after.payload(), before.payload()),
        };
        for &(before, after) in prefix.iter().rev() {
            let known_before = f.is_known(before.clone());
            let known_after = f.is_known(after.clone());
            order.known_before = f.and(known_before, order.known_before);
            order.known_after = f.and(known_after, order.known_after);
            let equal = f.eq(after.payload(), before.payload());
            let less = f.bv_compare("bvult", after.payload(), before.payload());
            let tie_lt = f.and(equal.clone(), order.decreasing);
            let tie_le = f.and(equal.clone(), order.nonincreasing);
            order.equal = f.and(equal, order.equal);
            order.decreasing = f.or(less.clone(), tie_lt);
            order.nonincreasing = f.or(less, tie_le);
        }
        Ok(order)
    }

    pub fn nonincreasing_holds(&self, f: &mut Formula) -> BoolTerm {
        let known = f.and(self.known_before.clone(), self.known_after.clone());
        f.and(known, self.nonincreasing.clone())
    }

    pub fn holds(&self, f: &mut Formula, strict: BoolTerm) -> BoolTerm {
        let known = f.and(self.known_before.clone(), self.known_after.clone());
        let ordered = f.ite(strict, self.decreasing.clone(), self.nonincreasing.clone());
        f.and(known, ordered)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexicographic_rejects_non_bitvector_logic_without_panicking() {
        let mut f = Formula::default();
        let arr = Logic {
            payload: f.array_input("arr_p".into(), 2, 8),
            special: f.array_input("arr_s".into(), 2, 8),
            width: 8,
            signed: false,
        };
        assert!(RankOrder::lexicographic(&mut f, &[(&arr, &arr)]).is_err());
    }
}
