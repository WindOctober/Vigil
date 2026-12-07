//! Addressed word updates and static write ownership.
use super::*;
use crate::symbolic::state::StorageId;
use packed_writes::{BitRange, PackedWrite};

#[derive(Clone, Eq, PartialEq)]
pub(super) struct Address {
    pub layout: std::sync::Arc<ArrayLayout>,
    pub key: Term,
    pub valid: BoolTerm,
}

#[derive(Clone, Eq, PartialEq)]
pub(super) struct StorageWrite {
    pub address: Option<Address>,
    pub packed: PackedWrite,
}
impl StorageWrite {
    pub fn apply(&self, f: &mut Formula, old: Logic) -> Logic {
        Self::apply_all(f, old, std::slice::from_ref(self))
    }
    pub fn apply_all(f: &mut Formula, mut old: Logic, mut writes: &[Self]) -> Logic {
        while let Some(first) = writes.first() {
            if let Some(addr) = &first.address {
                let n = writes
                    .iter()
                    .take_while(|w| w.address == first.address)
                    .count();
                let mut word = addr.layout.select(f, &old, addr.key.clone());
                let mut any = f.boolean(false);
                for w in &writes[..n] {
                    word = w.packed.apply(f, word);
                    any = f.or(any, w.packed.guard.clone());
                }
                let enabled = f.and(addr.valid.clone(), any);
                let updated = addr.layout.store(f, old.clone(), addr.key.clone(), word);
                old = f.logic_ite(enabled, updated, old);
                writes = &writes[n..];
            } else {
                old = first.packed.apply(f, old);
                writes = &writes[1..];
            }
        }
        old
    }
}

// Keep the last addressed word in a blocking frame. Reads still see the exact
// published array; subsequent writes need not read back through a guarded store.
#[derive(Clone)]
pub(super) struct ArrayBatch {
    base: Logic,
    addr: Address,
    word: Logic,
    any: BoolTerm,
    result: Logic,
    last: Option<(Logic, BitRange)>,
}
impl ArrayBatch {
    fn publish(&mut self, f: &mut Formula) -> Logic {
        let a = self.addr.layout.store(
            f,
            self.base.clone(),
            self.addr.key.clone(),
            self.word.clone(),
        );
        let enabled = f.and(self.addr.valid.clone(), self.any.clone());
        self.result = f.logic_ite(enabled, a, self.base.clone());
        self.result.clone()
    }
    pub fn push(
        f: &mut Formula,
        cache: &mut BTreeMap<StorageId, Self>,
        id: StorageId,
        old: Logic,
        write: &StorageWrite,
    ) -> Logic {
        let Some(addr) = &write.address else {
            cache.remove(&id);
            return write.apply(f, old);
        };
        let mut batch = cache
            .remove(&id)
            .filter(|b| b.addr == *addr && b.result == old)
            .unwrap_or_else(|| Self {
                word: addr.layout.select(f, &old, addr.key.clone()),
                addr: addr.clone(),
                base: old.clone(),
                result: old,
                last: None,
                any: f.boolean(false),
            });
        batch.last = Some((
            batch.word.clone(),
            BitRange {
                low: write.packed.low,
                width: write.packed.value.width,
            },
        ));
        batch.word = write.packed.apply(f, batch.word);
        batch.any = f.or(batch.any, write.packed.guard.clone());
        let result = batch.publish(f);
        cache.insert(id, batch);
        result
    }
    pub fn merge(
        f: &mut Formula,
        guard: &BoolTerm,
        yes: Option<&Self>,
        yv: &Logic,
        no: Option<&Self>,
        nv: &Logic,
    ) -> Option<Self> {
        let mut batch = yes.or(no)?.clone();
        let mut branch = |b: Option<&Self>, v: &Logic| {
            if let Some(b) = b
                && b.result == *v
                && b.base == batch.base
                && b.addr == batch.addr
            {
                Some((b.word.clone(), b.any.clone()))
            } else if *v == batch.base {
                Some((
                    batch.addr.layout.select(f, v, batch.addr.key.clone()),
                    f.boolean(false),
                ))
            } else {
                None
            }
        };
        let (a, ag) = branch(yes, yv)?;
        let (b, bg) = branch(no, nv)?;
        // A conditional lane write need only mux that lane, not the whole word.
        let difference = yes
            .filter(|v| v.word == a)
            .and_then(|v| v.last.as_ref())
            .filter(|(old, _)| old == &b)
            .map(|(_, r)| *r)
            .or_else(|| {
                no.filter(|v| v.word == b)
                    .and_then(|v| v.last.as_ref())
                    .filter(|(old, _)| old == &a)
                    .map(|(_, r)| *r)
            });
        batch.word = if let Some(r) = difference {
            let lane = f.logic_extract(a, r.low + r.width - 1, r.low);
            PackedWrite {
                low: r.low,
                value: lane,
                guard: guard.clone(),
            }
            .apply(f, b)
        } else {
            f.logic_ite(guard.clone(), a, b)
        };
        batch.last = None;
        batch.any = f.ite(guard.clone(), ag, bg);
        batch.publish(f);
        Some(batch)
    }
    pub fn result(&self) -> Logic {
        self.result.clone()
    }
}

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum WriteRegion {
    Bits(BitRange),
    Whole,
    Element { coords: Vec<u32>, span: BitRange },
}
impl WriteRegion {
    pub fn overlaps(&self, rhs: &Self) -> bool {
        match (self, rhs) {
            (Self::Whole, _) | (_, Self::Whole) => true,
            (Self::Bits(a), Self::Bits(b)) => a.overlaps(*b),
            (Self::Element { coords: a, span: x }, Self::Element { coords: b, span: y }) => {
                if a == b {
                    x.overlaps(*y)
                } else {
                    a.starts_with(b) || b.starts_with(a)
                }
            }
            _ => unreachable!("regions belong to one signal"),
        }
    }
    pub fn projection(&self, ty: &VirType) -> Result<BitRange> {
        match self {
            Self::Bits(r) => Ok(*r),
            Self::Whole => Ok(BitRange {
                low: 0,
                width: storage_shape(ty)?.0,
            }),
            Self::Element { coords, span } => {
                let mut ty = ty;
                let mut low = span.low;
                for &offset in coords {
                    let VirType::FixedArray { range, element } = ty else {
                        unreachable!()
                    };
                    low += (range.left.abs_diff(range.right) - offset) * storage_shape(element)?.0;
                    ty = element;
                }
                Ok(BitRange {
                    low,
                    width: span.width,
                })
            }
        }
    }
}
