//! SMT keys concatenate declaration-order offsets (outer dimension first).
use super::*;
use crate::symbolic::formula::Sort;
use packed_writes::{BitRange, PackedWrite};

const MAX_AGGREGATE_COMPARE_ELEMENTS: u32 = 1024;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ArrayLayout {
    pub dims: Vec<IndexRange>,
    pub dim_bits: Vec<u32>,
    pub index_width: u32,
    pub leaf: VirType,
    pub elem_width: u32,
    width: u32,
    special_width: u32,
    // Four-state runs in most-significant-first order.
    runs: Vec<BitRange>,
}

impl ArrayLayout {
    pub fn new(ty: &VirType) -> Result<Self> {
        let width = storage_shape(ty)?.0;
        let mut leaf = ty;
        let mut dims = vec![];
        let mut dim_bits = vec![];
        while let VirType::FixedArray { element, range } = leaf {
            dims.push(*range);
            dim_bits.push((32 - range.left.abs_diff(range.right).leading_zeros()).max(1));
            leaf = element;
        }
        assert!(!dims.is_empty());
        let mask = arrays::special_mask(leaf)?;
        let elem_width = mask.len() as u32;
        let mut runs = Vec::new();
        for (i, _) in mask.match_indices('1') {
            let low = elem_width - i as u32 - 1;
            if let Some(BitRange { low: prev, width }) = runs.last_mut()
                && *prev == low + 1
            {
                *prev = low;
                *width += 1;
            } else {
                runs.push(BitRange { low, width: 1 });
            }
        }
        Ok(Self {
            width,
            special_width: runs.iter().map(|r| r.width).sum(),
            runs,
            elem_width,
            leaf: leaf.clone(),
            index_width: dim_bits.iter().sum(),
            dim_bits,
            dims,
        })
    }

    fn spec_width(&self) -> u32 {
        if self.special_width == 0 {
            self.elem_width
        } else {
            self.special_width
        }
    }
    pub fn matches(&self, value: &Logic) -> bool {
        value.width == self.width
            && value.payload.sort()
                == (Sort::Array {
                    index: self.index_width,
                    element: self.elem_width,
                })
            && value.special.sort()
                == (Sort::Array {
                    index: self.index_width,
                    element: self.spec_width(),
                })
    }
    pub fn total_elements(&self) -> Option<u32> {
        self.dims.iter().try_fold(1u32, |n, r| {
            n.checked_mul(r.left.abs_diff(r.right).checked_add(1)?)
        })
    }

    pub fn is_full_power_of_two(&self) -> bool {
        self.dims
            .iter()
            .zip(&self.dim_bits)
            .all(|(r, bits)| u64::from(r.left.abs_diff(r.right)) + 1 == 1u64 << bits)
    }

    fn compare_count(&self) -> Result<u32> {
        self.total_elements()
            .filter(|&n| n <= MAX_AGGREGATE_COMPARE_ELEMENTS)
            .ok_or_else(|| unsupported("unpacked array comparison exceeds element limit"))
    }

    pub fn case_equal(&self, f: &mut Formula, a: &Logic, b: &Logic) -> Result<BoolTerm> {
        if !self.matches(a) || !self.matches(b) {
            return Err(unsupported("array layout mismatch"));
        }
        // Extensional SMT equality includes padding keys, which have no SV value.
        if self.is_full_power_of_two() {
            return Ok(f.same_value(a.clone(), b.clone()));
        }
        let mut eq = f.boolean(true);
        for i in 0..self.compare_count()? {
            let key = self.key(f, i);
            let x = self.select(f, a, key.clone());
            let y = self.select(f, b, key);
            let same = f.same_value(x, y);
            eq = f.and(eq, same);
        }
        Ok(eq)
    }

    pub fn logical_equal(
        &self,
        f: &mut Formula,
        a: &Logic,
        b: &Logic,
        negated: bool,
    ) -> Result<Logic> {
        if self.special_width == 0 {
            let eq = self.case_equal(f, a, b)?;
            let result = if negated { f.not(eq) } else { eq };
            return Ok(f.logic_from_bool(result));
        }
        if !self.matches(a) || !self.matches(b) {
            return Err(unsupported("array layout mismatch"));
        }
        // Four-state conjunction: a definite mismatch dominates X; otherwise
        // the result is X unless every element is definitely equal.
        let mut all_equal = f.boolean(true);
        let mut any_unequal = f.boolean(false);
        for i in 0..self.compare_count()? {
            let key = self.key(f, i);
            let x = self.select(f, a, key.clone());
            let y = self.select(f, b, key);
            let same = f.binary_logic(BinaryOp::Equal, x, y)?;
            let yes = f.is_true(same.clone());
            let different = f.unary_logic(UnaryOp::Not, same)?;
            let no = f.is_true(different);
            all_equal = f.and(all_equal, yes);
            any_unequal = f.or(any_unequal, no);
        }
        let equal_result = f.logic_known(1, u64::from(!negated), false);
        let unequal_result = f.logic_known(1, u64::from(negated), false);
        let unknown = f.logic_x(1, false);
        let maybe = f.logic_ite(all_equal, equal_result, unknown);
        Ok(f.logic_ite(any_unequal, unequal_result, maybe))
    }
    pub fn input(&self, f: &mut Formula, name: &str, four: bool) -> Logic {
        let payload = f.array_input(format!("{name}_p"), self.index_width, self.elem_width);
        let special = if four && self.special_width > 0 {
            f.array_input(format!("{name}_s"), self.index_width, self.special_width)
        } else {
            let zero = f.bits(self.spec_width(), 0);
            f.const_array(self.index_width, zero)
        };
        Logic {
            payload,
            special,
            width: self.width,
            signed: false,
        }
    }
    pub fn default(&self, f: &mut Formula, z: bool) -> Logic {
        let v = if z {
            f.logic_z(self.elem_width, false)
        } else {
            f.logic_x(self.elem_width, false)
        };
        let v = arrays::cast_storage(f, v, &self.leaf).expect("validated leaf");
        let s = self.compress(f, v.special);
        Logic {
            payload: f.const_array(self.index_width, v.payload),
            special: f.const_array(self.index_width, s),
            width: self.width,
            signed: false,
        }
    }
    fn compress(&self, f: &mut Formula, s: Term) -> Term {
        if self.special_width == 0 {
            return f.bits(self.elem_width, 0);
        }
        if self.special_width == self.elem_width {
            return s;
        }
        let mut out = None;
        for r in &self.runs {
            let bits = f.extract(s.clone(), r.low + r.width - 1, r.low);
            out = Some(match out {
                Some(hi) => f.concat(hi, bits),
                None => bits,
            });
        }
        out.unwrap()
    }
    fn expand(&self, f: &mut Formula, s: Term) -> Term {
        if self.special_width == 0 || self.special_width == self.elem_width {
            return s;
        }
        let mut offset = self.special_width;
        let mut top = self.elem_width;
        let mut parts = vec![];
        for r in &self.runs {
            if top > r.low + r.width {
                parts.push(f.bits(top - r.low - r.width, 0));
            }
            parts.push(f.extract(s.clone(), offset - 1, offset - r.width));
            offset -= r.width;
            top = r.low;
        }
        if top > 0 {
            parts.push(f.bits(top, 0));
        }
        parts.into_iter().reduce(|a, b| f.concat(a, b)).unwrap()
    }
    pub fn select(&self, f: &mut Formula, a: &Logic, k: Term) -> Logic {
        let s = f.select(a.special(), k.clone());
        Logic {
            payload: f.select(a.payload(), k),
            special: self.expand(f, s),
            width: self.elem_width,
            signed: false,
        }
    }
    pub fn store(&self, f: &mut Formula, a: Logic, k: Term, v: Logic) -> Logic {
        let s = self.compress(f, v.special);
        Logic {
            payload: f.store(a.payload, k.clone(), v.payload),
            special: f.store(a.special, k, s),
            ..a
        }
    }
    pub fn key(&self, f: &mut Formula, mut ordinal: u32) -> Term {
        let mut key = None;
        for (range, &w) in self.dims.iter().zip(&self.dim_bits).rev() {
            let len = range.left.abs_diff(range.right) + 1;
            let offset = f.bits(w, u64::from(ordinal % len));
            ordinal /= len;
            key = Some(match key {
                Some(lo) => f.concat(offset, lo),
                None => offset,
            });
        }
        key.unwrap()
    }
    pub fn address(f: &mut Formula, range: IndexRange, v: Logic) -> (Term, BoolTerm) {
        if range.left == 0
            && range.right >= 0
            && !v.signed
            && v.width <= 32
            && u64::from(range.right as u32) + 1 == 1u64 << v.width
        {
            return (v.payload(), f.is_known(v));
        }
        let width = v.width.saturating_add(u32::from(!v.signed)).max(33);
        let i = f.resize(v.payload(), width, v.signed);
        let bound = |f: &mut Formula, b: i32| {
            let bits = f.bits(32, b as u64);
            f.resize(bits, width, true)
        };
        let left = bound(f, range.left);
        let right = bound(f, range.right);
        let asc = range.left <= range.right;
        let (min, max) = if asc {
            (&left, &right)
        } else {
            (&right, &left)
        };
        let lo = f.bv_compare("bvsle", min.clone(), i.clone());
        let hi = f.bv_compare("bvsle", i.clone(), max.clone());
        let known = f.is_known(v);
        let bounds = f.and(lo, hi);
        let valid = f.and(known, bounds);
        let offset = if asc {
            f.bv("bvsub", i, left)
        } else {
            f.bv("bvsub", left, i)
        };
        let w = (32 - range.left.abs_diff(range.right).leading_zeros()).max(1);
        (f.resize(offset, w, false), valid)
    }
    pub fn count(&self) -> u32 {
        self.width / self.elem_width
    }
    // Static projections use logical bit coordinates; never allocate a flat state rail.
    pub fn slice(&self, f: &mut Formula, a: &Logic, span: BitRange) -> Logic {
        let mut bits = None;
        for (key, hit, low) in self.chunks(f, span).into_iter().rev() {
            let word = self.select(f, a, key);
            let part = f.logic_extract(word, low + hit.width - 1, low);
            bits = Some(match bits {
                Some(hi) => f.logic_concat(hi, part),
                None => part,
            });
        }
        bits.unwrap()
    }
    pub fn chunks(&self, f: &mut Formula, span: BitRange) -> Vec<(Term, BitRange, u32)> {
        (span.low / self.elem_width..=(span.low + span.width - 1) / self.elem_width)
            .map(|lane| {
                let start = lane * self.elem_width;
                let hit = span
                    .intersection(BitRange {
                        low: start,
                        width: self.elem_width,
                    })
                    .unwrap();
                (self.key(f, self.count() - 1 - lane), hit, hit.low - start)
            })
            .collect()
    }
    pub fn overlay(&self, f: &mut Formula, mut a: Logic, span: BitRange, bits: Logic) -> Logic {
        for (key, hit, low) in self.chunks(f, span) {
            let start = hit.low - span.low;
            let value = f.logic_extract(bits.clone(), start + hit.width - 1, start);
            let old = self.select(f, &a, key.clone());
            let guard = f.boolean(true);
            let word = PackedWrite { low, value, guard }.apply(f, old);
            a = self.store(f, a, key, word);
        }
        a
    }
}

pub(super) fn storage_bits(f: &mut Formula, ty: &VirType, v: Logic, r: BitRange) -> Result<Logic> {
    if matches!(v.payload.sort(), Sort::Array { .. }) {
        Ok(ArrayLayout::new(ty)?.slice(f, &v, r))
    } else {
        Ok(f.logic_extract(v, r.low + r.width - 1, r.low))
    }
}
pub(super) fn storage_input(
    f: &mut Formula,
    name: &str,
    ty: &VirType,
    unknown: bool,
) -> Result<Logic> {
    if matches!(ty, VirType::FixedArray { .. }) {
        return Ok(ArrayLayout::new(ty)?.input(f, name, unknown));
    }
    let (w, s, four) = storage_shape(ty)?;
    Ok(f.logic_input(name, w, s, four && unknown))
}
pub(super) fn storage_default(f: &mut Formula, ty: &VirType) -> Result<Logic> {
    if matches!(ty, VirType::FixedArray { .. }) {
        return Ok(ArrayLayout::new(ty)?.default(f, false));
    }
    let (w, s, four) = storage_shape(ty)?;
    let value = if four {
        f.logic_x(w, s)
    } else {
        f.logic_known(w, 0, s)
    };
    arrays::cast_storage(f, value, ty)
}

impl Logic {
    /// Observe a single leaf by declaration-order ordinal, expanding its X/Z rail.
    pub fn array_leaf(&self, f: &mut Formula, ty: &VirType, ordinal: u32) -> Result<Logic> {
        if !matches!(ty, VirType::FixedArray { .. }) {
            return Err(unsupported("expected fixed array"));
        }
        let layout = ArrayLayout::new(ty)?;
        if ordinal >= layout.count() || !layout.matches(self) {
            return Err(unsupported("invalid array leaf projection"));
        }
        let k = layout.key(f, ordinal);
        Ok(layout.select(f, self, k))
    }
}
