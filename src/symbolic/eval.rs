//! Ground interpretation of the solver DAG. Never substitute a guessed value
//! for a derived node: a pin on an expression is a check, not an assignment.
use super::formula::{Formula, Node, Sort, Term, reachable};
use crate::solver::{Op, operation, validate_args};
use num_bigint::BigInt;
use std::{
    collections::{BTreeMap, HashMap},
    rc::Rc,
};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct BitVal {
    pub width: u32,
    pub n: BigInt,
}
impl BitVal {
    pub fn new(width: u32, n: impl Into<BigInt>) -> Self {
        let n = n.into();
        Self {
            width,
            n: if n.sign() != num_bigint::Sign::Minus && n.bits() <= u64::from(width) {
                n
            } else {
                n & ((BigInt::from(1) << width) - 1)
            },
        }
    }
    pub fn binary(s: &str) -> Self {
        Self::new(
            s.len() as u32,
            BigInt::parse_bytes(s.as_bytes(), 2).unwrap(),
        )
    }
    fn signed(&self) -> BigInt {
        if self.n.bit((self.width - 1).into()) {
            &self.n - (BigInt::from(1) << self.width)
        } else {
            self.n.clone()
        }
    }
    pub fn term(&self, f: &mut Formula) -> Term {
        f.binary_literal(format!(
            "{:0>w$}",
            self.n.to_str_radix(2),
            w = self.width as usize
        ))
    }
}
#[derive(Clone, Debug)]
pub(crate) struct GroundArray {
    pub index: u32,
    pub element: u32,
    pub default: BitVal,
    pub entries: BTreeMap<BitVal, BitVal>,
}
impl GroundArray {
    pub fn new(index: u32, default: BitVal) -> Self {
        Self {
            index,
            element: default.width,
            default,
            entries: BTreeMap::new(),
        }
    }
    fn at(&self, k: &BitVal) -> &BitVal {
        self.entries.get(k).unwrap_or(&self.default)
    }
    pub fn store(&mut self, k: BitVal, v: BitVal) {
        if v == self.default {
            self.entries.remove(&k);
        } else {
            self.entries.insert(k, v.clone());
            if self.index <= 12
                && self.entries.len() == 1 << self.index
                && self.entries.values().all(|e| *e == v)
            {
                self.default = v;
                self.entries.clear();
            }
        }
    }
}
impl PartialEq for GroundArray {
    fn eq(&self, b: &Self) -> bool {
        if (self.index, self.element) != (b.index, b.element) {
            return false;
        }
        if self.default == b.default {
            return self.entries == b.entries;
        }
        // Different defaults can denote the same function only if their explicit keys cover the domain.
        let Some(size) = 1usize.checked_shl(self.index) else {
            return false;
        };
        self.entries.len()
            + b.entries
                .keys()
                .filter(|k| !self.entries.contains_key(*k))
                .count()
            == size
            && self.entries.iter().all(|(k, v)| v == b.at(k))
            && b.entries.iter().all(|(k, v)| v == self.at(k))
    }
}
impl Eq for GroundArray {}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum EvalValue {
    Bool(bool),
    Bits(BitVal),
    Array(Rc<GroundArray>),
}
impl EvalValue {
    pub fn to_term(&self, f: &mut Formula) -> Term {
        match self {
            Self::Bool(b) => f.boolean(*b).into(),
            Self::Bits(v) => v.term(f),
            Self::Array(a) => {
                let d = a.default.term(f);
                let mut t = f.const_array(a.index, d);
                for (k, v) in &a.entries {
                    let k = k.term(f);
                    let v = v.term(f);
                    t = f.store(t, k, v);
                }
                t
            }
        }
    }
    pub fn zero(s: Sort) -> Self {
        match s {
            Sort::Bool => Self::Bool(false),
            Sort::Bits(w) => Self::Bits(BitVal::new(w, 0)),
            Sort::Array { index, element } => {
                Self::Array(Rc::new(GroundArray::new(index, BitVal::new(element, 0))))
            }
        }
    }
    fn sort(&self) -> Sort {
        match self {
            Self::Bool(_) => Sort::Bool,
            Self::Bits(b) => Sort::Bits(b.width),
            Self::Array(a) => Sort::Array {
                index: a.index,
                element: a.element,
            },
        }
    }
    fn bits(&self) -> Option<&BitVal> {
        if let Self::Bits(b) = self {
            Some(b)
        } else {
            None
        }
    }
}
enum CompiledNode {
    Input(String),
    Const(EvalValue),
    App(Op, Vec<usize>, u32),
}
pub(crate) struct CompiledDag {
    nodes: Vec<CompiledNode>,
    sorts: Vec<Sort>,
    pub roots: Vec<usize>,
}
impl CompiledDag {
    pub fn new(roots: &[Term]) -> Result<Self, String> {
        let mut nodes = vec![];
        let mut ids = HashMap::new();
        let mut sorts = vec![];
        let mut symbols = std::collections::HashSet::new();
        for t in reachable(roots) {
            let n = match t.node() {
                Node::Input(s) => {
                    if !symbols.insert((t.namespace(), s)) {
                        return Err(format!("input symbol has inconsistent sorts: {s}"));
                    }
                    CompiledNode::Input(s.clone())
                }
                Node::Bool(b) => CompiledNode::Const(EvalValue::Bool(*b)),
                Node::Bits(s) => CompiledNode::Const(EvalValue::Bits(BitVal::binary(s))),
                Node::ConstArray(s) => {
                    let Sort::Array { index, .. } = t.sort() else {
                        return Err("invalid constant array".into());
                    };
                    CompiledNode::Const(EvalValue::Array(Rc::new(GroundArray::new(
                        index,
                        BitVal::binary(s),
                    ))))
                }
                Node::App(op, args) => {
                    let (op, ix) = operation(op).map_err(|e| e.to_string())?;
                    validate_args(op, &ix, args, Term::sort, t.sort())
                        .map_err(|e| e.to_string())?;
                    CompiledNode::App(
                        op,
                        args.iter().map(|t| ids[t]).collect(),
                        ix.get(1).copied().unwrap_or(0),
                    )
                }
            };
            ids.insert(t, nodes.len());
            nodes.push(n);
            sorts.push(t.sort());
        }
        Ok(Self {
            nodes,
            sorts,
            roots: roots.iter().map(|t| ids[t]).collect(),
        })
    }
    pub fn conjuncts(&self, i: usize) -> Vec<usize> {
        let mut out = vec![];
        let mut pending = vec![i];
        let mut seen = vec![false; self.nodes.len()];
        while let Some(i) = pending.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            if let CompiledNode::App(Op::And, args, _) = &self.nodes[i] {
                pending.extend(args);
            } else {
                out.push(i);
            }
        }
        out
    }
    pub fn describe(&self, i: usize) -> String {
        match &self.nodes[i] {
            CompiledNode::Input(n) => n.clone(),
            CompiledNode::App(op, a, _) => format!(
                "{op:?} #{i} ({})",
                a.iter()
                    .map(|&j| match &self.nodes[j] {
                        CompiledNode::Input(n) => n.clone(),
                        _ => format!("#{j}"),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            CompiledNode::Const(_) => format!("constant #{i}"),
        }
    }
    fn apply(
        &self,
        i: usize,
        op: Op,
        a: &[usize],
        low: u32,
        v: &[Option<EvalValue>],
    ) -> Option<EvalValue> {
        use EvalValue::*;
        let get = |j: usize| v[*a.get(j)?].as_ref();
        let b = |j| get(j)?.bits();
        let truth = |j| match get(j)? {
            Bool(b) => Some(*b),
            _ => None,
        };
        let bits = |n| match self.sorts[i] {
            Sort::Bits(w) => Some(Bits(BitVal::new(w, n))),
            _ => None,
        };
        Some(match op {
            Op::Not => Bool(!truth(0)?),
            Op::And | Op::Or => {
                let dom = op == Op::Or;
                Bool(if truth(0) == Some(dom) || truth(1) == Some(dom) {
                    dom
                } else {
                    truth(0)?;
                    truth(1)?;
                    !dom
                })
            }
            Op::Equal => Bool(get(0)? == get(1)?),
            Op::Ite => get(if truth(0)? { 1 } else { 2 })?.clone(),
            Op::Store => {
                let Array(mut arr) = get(0)?.clone() else {
                    return None;
                };
                Rc::make_mut(&mut arr).store(b(1)?.clone(), b(2)?.clone());
                Array(arr)
            }
            Op::Select => {
                let mut j = a[0];
                loop {
                    if let Some(Array(arr)) = &v[j] {
                        break Bits(
                            if arr.entries.is_empty() {
                                &arr.default
                            } else {
                                arr.at(b(1)?)
                            }
                            .clone(),
                        );
                    }
                    let CompiledNode::App(Op::Store, args, _) = &self.nodes[j] else {
                        return None;
                    };
                    if args[1] == a[1] || v[args[1]].as_ref()?.bits()? == b(1)? {
                        break v[args[2]].clone()?;
                    }
                    j = args[0];
                }
            }
            Op::BvNot => return bits(!&b(0)?.n),
            Op::BvNeg => return bits(-&b(0)?.n),
            Op::ZeroExtend => return bits(b(0)?.n.clone()),
            Op::SignExtend => return bits(b(0)?.signed()),
            Op::Extract => return bits(&b(0)?.n >> low),
            _ => {
                let (x, y) = (b(0)?, b(1)?);
                let n = match op {
                    Op::BvAnd => &x.n & &y.n,
                    Op::BvOr => &x.n | &y.n,
                    Op::BvXor => &x.n ^ &y.n,
                    Op::Add => &x.n + &y.n,
                    Op::Sub => &x.n - &y.n,
                    Op::Mul => &x.n * &y.n,
                    Op::Udiv | Op::Sdiv if y.n == 0.into() => {
                        BigInt::from(if op == Op::Sdiv && x.n.bit(u64::from(x.width - 1)) {
                            1
                        } else {
                            -1
                        })
                    }
                    Op::Urem | Op::Srem if y.n == 0.into() => x.n.clone(),
                    Op::Udiv => &x.n / &y.n,
                    Op::Sdiv => x.signed() / y.signed(),
                    Op::Urem => &x.n % &y.n,
                    Op::Srem => x.signed() % y.signed(),
                    Op::Shl | Op::Lshr | Op::Ashr => {
                        let k = u32::try_from(&y.n).unwrap_or(x.width).min(x.width);
                        match op {
                            Op::Shl => &x.n << k,
                            Op::Ashr => x.signed() >> k,
                            _ => &x.n >> k,
                        }
                    }
                    Op::Concat => (&x.n << y.width) | &y.n,
                    Op::Ult => return Some(Bool(x.n < y.n)),
                    Op::Ule => return Some(Bool(x.n <= y.n)),
                    Op::Ugt => return Some(Bool(x.n > y.n)),
                    Op::Uge => return Some(Bool(x.n >= y.n)),
                    Op::Slt => return Some(Bool(x.signed() < y.signed())),
                    Op::Sle => return Some(Bool(x.signed() <= y.signed())),
                    Op::Sgt => return Some(Bool(x.signed() > y.signed())),
                    Op::Sge => return Some(Bool(x.signed() >= y.signed())),
                    _ => return None,
                };
                return bits(n);
            }
        })
    }
    /// Pins constrain expressions; only genuine inputs may acquire a binding. Unit rules
    /// run to saturation before checking *all* conjuncts, pins and requested outputs.
    pub fn run(
        &self,
        pins: &[(usize, EvalValue)],
        clauses: &[usize],
        defaults: &[(usize, EvalValue)],
    ) -> Result<Vec<Option<EvalValue>>, String> {
        let mut v = vec![None; self.nodes.len()];
        for (i, p) in pins {
            if self.sorts[*i] != p.sort() {
                return Err(format!("pin sort mismatch: {}", self.describe(*i)));
            }
            if matches!(self.nodes[*i], CompiledNode::Input(_)) {
                v[*i] = Some(p.clone());
            }
        }
        let mut complete = false;
        loop {
            for (i, node) in self.nodes.iter().enumerate() {
                if v[i].is_none() {
                    v[i] = match node {
                        CompiledNode::Input(_) => None,
                        CompiledNode::Const(c) => Some(c.clone()),
                        CompiledNode::App(op, args, low) => self.apply(i, *op, args, *low, &v),
                    };
                }
            }
            let mut changed = false;
            for &i in clauses {
                if v[i] == Some(EvalValue::Bool(false)) {
                    return Err(format!("false conjunct: {}", self.describe(i)));
                }
                if v[i].is_some() {
                    continue;
                }
                let bind = match &self.nodes[i] {
                    CompiledNode::Input(_) => Some((i, EvalValue::Bool(true))),
                    CompiledNode::App(Op::Not, a, _) => Some((a[0], EvalValue::Bool(false))),
                    CompiledNode::App(Op::Equal, a, _) => [(a[0], a[1]), (a[1], a[0])]
                        .into_iter()
                        .find_map(|(l, r)| v[r].clone().map(|p| (l, p))),
                    _ => None,
                };
                if let Some((j, p)) = bind
                    && matches!(self.nodes[j], CompiledNode::Input(_))
                    && v[j].is_none()
                {
                    v[j] = Some(p);
                    changed = true;
                }
            }
            if !changed && !complete {
                complete = true;
                for (i, default) in defaults {
                    let i = *i;
                    if v[i].is_none() && matches!(self.nodes[i], CompiledNode::Input(_)) {
                        if default.sort() != self.sorts[i] {
                            return Err(format!("default sort mismatch: {}", self.describe(i)));
                        }
                        v[i] = Some(default.clone());
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for &i in clauses {
            if v[i] != Some(EvalValue::Bool(true)) {
                return Err(format!("unresolved conjunct: {}", self.describe(i)));
            }
        }
        for (i, p) in pins {
            if v[*i].as_ref() != Some(p) {
                return Err(format!("pin mismatch: {}", self.describe(*i)));
            }
        }
        Ok(v)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use EvalValue::{Array, Bits, Bool};
    fn bits(w: u32, v: i32) -> EvalValue {
        Bits(BitVal::new(w, v))
    }
    fn eval(t: Term, pins: &[(Term, EvalValue)]) -> Option<EvalValue> {
        let mut roots = vec![t];
        roots.extend(pins.iter().map(|(t, _)| t.clone()));
        let dag = CompiledDag::new(&roots).unwrap();
        let pins = dag.roots[1..]
            .iter()
            .zip(pins)
            .map(|(&i, (_, v))| (i, v.clone()))
            .collect::<Vec<_>>();
        dag.run(&pins, &[], &[]).unwrap()[dag.roots[0]].clone()
    }
    #[test]
    fn bitvector_operators() {
        let mut f = Formula::default();
        let x = f.input("x".into(), 8);
        let y = f.input("y".into(), 8);
        let pins = [(x.clone(), bits(8, -7)), (y.clone(), bits(8, 2))];
        for (op, expected) in [
            ("bvand", 0),
            ("bvor", 251),
            ("bvxor", 251),
            ("bvadd", 251),
            ("bvsub", 247),
            ("bvmul", 242),
            ("bvudiv", 124),
            ("bvurem", 1),
            ("bvsdiv", -3),
            ("bvsrem", -1),
            ("bvshl", 228),
            ("bvlshr", 62),
            ("bvashr", -2),
        ] {
            assert_eq!(
                eval(f.bv(op, x.clone(), y.clone()), &pins),
                Some(bits(8, expected)),
                "{op}"
            );
        }
        for (op, expected) in [
            ("bvule", false),
            ("bvult", false),
            ("bvuge", true),
            ("bvugt", true),
            ("bvsle", true),
            ("bvslt", true),
            ("bvsge", false),
            ("bvsgt", false),
        ] {
            assert_eq!(
                eval(f.bv_compare(op, x.clone(), y.clone()).into(), &pins),
                Some(Bool(expected)),
                "{op}"
            );
        }
        for (op, v) in [("bvnot", 6), ("bvneg", 7)] {
            assert_eq!(
                eval(f.app(Sort::Bits(8), op, vec![x.clone()]), &pins),
                Some(bits(8, v))
            );
        }
        assert_eq!(eval(f.extract(x.clone(), 4, 1), &pins), Some(bits(4, 12)));
        assert_eq!(
            eval(f.resize(x.clone(), 128, true), &pins),
            Some(bits(128, -7))
        );
        assert_eq!(
            eval(f.resize(x.clone(), 128, false), &pins),
            Some(bits(128, 249))
        );
        assert_eq!(
            eval(f.concat(x.clone(), y.clone()), &pins),
            Some(bits(16, 0xf902))
        );
        for n in [-128, -6, 0, 4] {
            let pins = [(x.clone(), bits(8, n)), (y.clone(), bits(8, 0))];
            for (op, v) in [
                ("bvudiv", -1),
                ("bvurem", n),
                ("bvsdiv", if n < 0 { 1 } else { -1 }),
                ("bvsrem", n),
            ] {
                assert_eq!(
                    eval(f.bv(op, x.clone(), y.clone()), &pins),
                    Some(bits(8, v)),
                    "{op}"
                );
            }
        }
        let x = f.input("wide".into(), 257);
        let y = f.bits(257, 3);
        let n = BigInt::from(1) << 200;
        assert_eq!(
            eval(
                f.bv("bvmul", x.clone(), y),
                &[(x, Bits(BitVal::new(257, &n + 2)))]
            ),
            Some(Bits(BitVal::new(257, n * 3 + 6)))
        );
    }
    #[test]
    fn boolean_short_circuits_and_fixpoint() {
        let mut f = Formula::default();
        let a = f.bool_input("a".into());
        let b = f.bool_input("b".into());
        assert_eq!(
            eval(
                f.or(a.clone(), b.clone()).into(),
                &[(a.clone().into(), Bool(true))]
            ),
            Some(Bool(true))
        );
        assert_eq!(
            eval(
                f.and(a.clone(), b.clone()).into(),
                &[(b.clone().into(), Bool(false))]
            ),
            Some(Bool(false))
        );
        let x = f.input("x".into(), 1);
        let one = f.bits(1, 1);
        let ite = f.ite(a.clone(), one.clone(), x.clone());
        assert_eq!(
            eval(ite, &[(a.clone().into(), Bool(true))]),
            Some(bits(1, 1))
        );
        let y = f.input("y".into(), 1);
        let mut c = f.eq(y.clone(), x.clone());
        let set = f.eq(y, one);
        c = f.and(c, set);
        let not = f.not(b.clone());
        c = f.and(c, not);
        c = f.and(c, a.clone());
        let dag = CompiledDag::new(&[c.into(), x, a.into(), b.into()]).unwrap();
        let clauses = dag.conjuncts(dag.roots[0]);
        let v = dag.run(&[], &clauses, &[]).unwrap();
        assert_eq!(v[dag.roots[1]], Some(bits(1, 1)));
        assert_eq!(v[dag.roots[2]], Some(Bool(true)));
        assert_eq!(v[dag.roots[3]], Some(Bool(false)));
        assert!(
            dag.run(&[(dag.roots[1], bits(1, 0))], &clauses, &[])
                .is_err()
        );
        assert!(
            dag.run(&[(dag.roots[1], Bool(false))], &clauses, &[])
                .is_err()
        );
    }
    #[test]
    fn unresolved_constraints_and_derived_pins_fail_closed() {
        let mut f = Formula::default();
        let a = f.bool_input("a".into());
        let b = f.bool_input("b".into());
        let or = f.or(a.clone(), b.clone());
        let not = f.not(a.clone());
        let dag = CompiledDag::new(&[or.into(), not.into(), a.into(), b.into()]).unwrap();
        let [or, not, a, b] = dag.roots[..] else {
            unreachable!()
        };
        assert!(dag.run(&[], &[or], &[]).is_err());
        assert!(dag.run(&[(or, Bool(true))], &[or], &[]).is_err());
        assert!(dag.run(&[(b, Bool(false))], &[or, not], &[]).is_err());
        assert!(
            dag.run(&[(a, Bool(true)), (a, Bool(false))], &[], &[])
                .is_err()
        );
    }
    #[test]
    fn arrays_are_extensional_and_partial_reads_do_not_need_the_base() {
        let val = |v| BitVal::new(8, v);
        let mut arr = GroundArray::new(1, val(0));
        let mut other = GroundArray::new(1, val(2));
        let key = |i| BitVal::new(1, i);
        arr.store(key(1), val(2));
        other.store(key(0), val(0));
        assert_eq!(arr, other);
        arr.store(key(0), val(2));
        assert!(arr.entries.is_empty());
        assert_eq!(arr.default, val(2));
        arr.store(key(0), val(2));
        assert!(arr.entries.is_empty());
        let mut f = Formula::default();
        let base = f.array_input("base".into(), 1, 8);
        let k = f.input("k".into(), 1);
        let j = f.input("j".into(), 1);
        let v = f.bits(8, 12);
        let write = f.store(base.clone(), k.clone(), v);
        let read = f.select(write.clone(), j.clone());
        let mut pins = vec![(j.clone(), bits(1, 1)), (k.clone(), bits(1, 1))];
        assert_eq!(eval(read.clone(), &pins), Some(bits(8, 12)));
        pins[0].1 = bits(1, 0);
        assert_eq!(eval(read.clone(), &pins), None);
        let a = Array(Rc::new(arr));
        pins.push((base.clone(), a.clone()));
        assert_eq!(eval(read, &pins), Some(bits(8, 2)));
        let term = a.to_term(&mut f);
        assert_eq!(eval(term, &[]), Some(a.clone()));
        let eq = f.eq(base.clone(), write);
        assert_eq!(eval(eq.into(), &pins), Some(Bool(false)));
        let sel = f.select(base, j);
        assert_eq!(eval(sel, &[pins.pop().unwrap()]), Some(bits(8, 2)));
    }
}
