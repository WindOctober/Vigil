//! Hash-consed, quantifier-free Boolean, bit-vector, and array formulas.

use internment::ArcIntern;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::fmt::{Display, Formatter, Write};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum Sort {
    Bool,
    Bits(u32),
    Array { index: u32, element: u32 },
}

/// An owned, immutable expression. Cloning shares the node and its descendants.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Term(ArcIntern<Expression>);

/// A Boolean formula over the shared expression DAG, not an SV four-state value.
///
/// Construction is restricted to Boolean operations or a checked conversion.
/// A one-bit vector is not implicitly a Boolean:
///
/// ```compile_fail
/// use vigil::symbolic::formula::{BoolTerm, Formula};
/// let mut f = Formula::default();
/// let condition = BoolTerm(f.bits(1, 1));
/// ```
///
/// Boolean consumers reject untyped expressions at compile time:
///
/// ```compile_fail
/// use vigil::symbolic::formula::Formula;
/// let mut f = Formula::default();
/// let bits = f.bits(1, 1);
/// let condition = f.boolean(true);
/// f.and(condition, bits);
/// ```
///
/// ```compile_fail
/// use vigil::{solver::Query, symbolic::formula::Formula};
/// let mut f = Formula::default();
/// Query::new(&[f.bits(1, 1)], &[]);
/// ```
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct BoolTerm(Term);

impl BoolTerm {
    pub(crate) fn is_false(&self) -> bool {
        matches!(self.node(), Node::Bool(false))
    }

    /// Match only a solver Boolean negation, never SystemVerilog four-state `!`.
    fn negated_operand(&self) -> Option<&Term> {
        match self.node() {
            Node::App(op, args) if op == "not" => args.first(),
            _ => None,
        }
    }

    /// A conjunction of assertion roots, without traversing any operand DAG.
    pub(crate) fn contradictory(terms: &[Self]) -> bool {
        if terms.iter().any(Self::is_false) {
            return true;
        }
        let mut negations = terms.iter().filter_map(Self::negated_operand).peekable();
        if negations.peek().is_none() {
            return false;
        }
        let roots: HashSet<&Term> = terms.iter().map(AsRef::as_ref).collect();
        negations.any(|term| roots.contains(term))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExpectedBool(pub Sort);

impl Display for ExpectedBool {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "expected Bool, found {:?}", self.0)
    }
}

impl std::error::Error for ExpectedBool {}

impl TryFrom<Term> for BoolTerm {
    type Error = ExpectedBool;

    fn try_from(term: Term) -> Result<Self, Self::Error> {
        if term.sort() == Sort::Bool {
            Ok(Self(term))
        } else {
            Err(ExpectedBool(term.sort()))
        }
    }
}

impl From<BoolTerm> for Term {
    fn from(value: BoolTerm) -> Self {
        value.0
    }
}

impl std::ops::Deref for BoolTerm {
    type Target = Term;

    fn deref(&self) -> &Term {
        &self.0
    }
}

impl AsRef<Term> for BoolTerm {
    fn as_ref(&self) -> &Term {
        &self.0
    }
}

impl Display for BoolTerm {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        Display::fmt(&self.0, f)
    }
}

#[derive(Eq, Hash, PartialEq)]
struct Expression {
    sort: Sort,
    node: Node,
    // Only inputs have a namespace; constants and closed subexpressions can be shared.
    namespace: Option<u64>,
}

// ArcIntern owns reference counting and removes a dead node from its interner
// before dropping Expression. Flatten the resulting child releases so a deep
// DAG cannot exhaust the Rust stack. No lock is held while a child is dropped.
impl Drop for Expression {
    fn drop(&mut self) {
        let Node::App(_, children) = &mut self.node else {
            return;
        };
        if children.is_empty() {
            return;
        }
        static RELEASES: Mutex<(bool, Vec<Term>)> = Mutex::new((false, Vec::new()));
        {
            let mut queue = RELEASES.lock().unwrap();
            queue.1.append(children);
            if queue.0 {
                return;
            }
            queue.0 = true;
        }
        loop {
            let next = {
                let mut queue = RELEASES.lock().unwrap();
                let next = queue.1.pop();
                if next.is_none() {
                    queue.0 = false;
                }
                next
            };
            match next {
                Some(term) => drop(term),
                None => break,
            }
        }
    }
}

impl Term {
    pub(crate) fn node(&self) -> &Node {
        &self.0.node
    }

    pub fn sort(&self) -> Sort {
        self.0.sort
    }

    pub(crate) fn namespace(&self) -> Option<u64> {
        self.0.namespace
    }
}

impl std::fmt::Debug for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        Display::fmt(self, f)
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        // Diagnostic identity only, never serialized or used as a solver symbol.
        write!(f, "t{:p}", self.0.as_ref())
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Node {
    Input(String),
    Bool(bool),
    Bits(String),
    ConstArray(String),
    App(String, Vec<Term>),
}

#[derive(Clone, Debug)]
pub struct Formula {
    // Clones preserve variable identity, not a mutable expression array.
    namespace: u64,
}

impl Default for Formula {
    fn default() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let namespace = NEXT
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .expect("symbol namespace exhausted");
        Self { namespace }
    }
}

/// Iterative postorder traversal: shared descendants appear once, before parents.
pub(crate) fn reachable(roots: &[Term]) -> Vec<&Term> {
    let mut seen = HashSet::new();
    let mut ordered = Vec::new();
    let mut pending: Vec<_> = roots.iter().rev().map(|t| (t, false)).collect();
    while let Some((term, expanded)) = pending.pop() {
        if expanded {
            ordered.push(term);
        } else if seen.insert(term) {
            pending.push((term, true));
            if let Node::App(_, args) = term.node() {
                pending.extend(args.iter().rev().map(|t| (t, false)));
            }
        }
    }
    ordered
}

impl Formula {
    /// Alpha-rename a whole frame together in one postorder pass, including its hidden local choices.
    pub(crate) fn fresh_frame(roots: &[Term]) -> Vec<Term> {
        let mut f = Self::default();
        let ordered = reachable(roots);
        let mut mapped: HashMap<&Term, Term> = HashMap::with_capacity(ordered.len());
        let mut next_input = 0usize;
        for term in ordered {
            let value = match term.node() {
                Node::Input(_) => {
                    let name = format!("v{next_input}");
                    next_input += 1;
                    match term.sort() {
                        Sort::Bool => f.bool_input(name).into(),
                        Sort::Bits(w) => f.input(name, w),
                        Sort::Array { index, element } => f.array_input(name, index, element),
                    }
                }
                Node::App(op, args) => {
                    let children: Vec<Term> = args.iter().map(|a| mapped[a].clone()).collect();
                    if children.iter().zip(args).all(|(new, old)| new == old) {
                        term.clone()
                    } else {
                        f.app(term.sort(), op, children)
                    }
                }
                _ => term.clone(),
            };
            mapped.insert(term, value);
        }
        roots.iter().map(|r| mapped[r].clone()).collect()
    }

    /// Simultaneous, sort-preserving substitution. Replacements are not recursively
    /// substituted; untouched inputs retain their original namespaces.
    pub(crate) fn substitute<T>(
        &mut self,
        roots: &[T],
        replacements: &HashMap<Term, Term>,
    ) -> Vec<T>
    where
        T: Clone + Into<Term> + TryFrom<Term>,
        <T as TryFrom<Term>>::Error: std::fmt::Debug,
    {
        let roots: Vec<Term> = roots.iter().cloned().map(Into::into).collect();
        for (old, new) in replacements {
            assert_eq!(old.sort(), new.sort());
        }
        let mut mapped: HashMap<Term, Term> = HashMap::new();
        for term in reachable(&roots) {
            let value = if let Some(value) = replacements.get(term) {
                value.clone()
            } else if let Node::App(op, args) = term.node() {
                self.app(
                    term.sort(),
                    op,
                    args.iter().map(|a| mapped[a].clone()).collect(),
                )
            } else {
                term.clone()
            };
            mapped.insert(term.clone(), value);
        }
        roots
            .iter()
            .map(|r| T::try_from(mapped[r].clone()).expect("substitution preserves root sort"))
            .collect()
    }

    /// Reachable shared definitions in topological order, for inspection only.
    pub fn describe(&self, roots: &[Term]) -> String {
        let mut out = String::new();
        for term in reachable(roots) {
            let sort = term.sort();
            let node = term.node();
            let expression = match node {
                Node::Input(name) => format!("input({name})"),
                Node::Bool(value) => value.to_string(),
                Node::ConstArray(value) => format!("const_array(0b{value})"),
                Node::Bits(value) => format!("0b{value}"),
                Node::App(op, args) => format!(
                    "{op}({})",
                    args.iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            };
            writeln!(out, "{term}: {sort:?} = {expression}").unwrap();
        }
        out
    }
    fn intern(&mut self, sort: Sort, node: Node) -> Term {
        let namespace = matches!(node, Node::Input(_)).then_some(self.namespace);
        Term(ArcIntern::new(Expression {
            sort,
            node,
            namespace,
        }))
    }

    pub fn boolean(&mut self, value: bool) -> BoolTerm {
        BoolTerm(self.intern(Sort::Bool, Node::Bool(value)))
    }

    pub fn bits(&mut self, width: u32, value: u64) -> Term {
        assert!(width > 0);
        let digits = (0..width)
            .rev()
            .map(|i| {
                if i < 64 && value & (1u64 << i) != 0 {
                    '1'
                } else {
                    '0'
                }
            })
            .collect();
        self.binary_literal(digits)
    }

    pub fn binary_literal(&mut self, digits: String) -> Term {
        assert!(!digits.is_empty() && digits.bytes().all(|b| b == b'0' || b == b'1'));
        self.intern(Sort::Bits(digits.len() as u32), Node::Bits(digits))
    }

    pub fn ones(&mut self, width: u32) -> Term {
        self.binary_literal("1".repeat(width as usize))
    }

    pub fn input(&mut self, name: String, width: u32) -> Term {
        assert!(
            width > 0
                && !name.is_empty()
                && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        );
        self.intern(Sort::Bits(width), Node::Input(name))
    }

    pub fn array_input(&mut self, name: String, index: u32, element: u32) -> Term {
        assert!(
            index > 0
                && element > 0
                && !name.is_empty()
                && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        );
        self.intern(Sort::Array { index, element }, Node::Input(name))
    }

    pub fn const_array(&mut self, index: u32, value: Term) -> Term {
        let (Sort::Bits(element), Node::Bits(digits)) = (value.sort(), value.node()) else {
            panic!("constant array requires a bit-vector literal")
        };
        assert!(index > 0);
        self.intern(
            Sort::Array { index, element },
            Node::ConstArray(digits.clone()),
        )
    }

    pub fn select(&mut self, mut array: Term, key: Term) -> Term {
        let Sort::Array { index, element } = array.sort() else {
            panic!("expected array")
        };
        assert_eq!(key.sort(), Sort::Bits(index));
        loop {
            match array.node() {
                Node::ConstArray(bits) => return self.binary_literal(bits.clone()),
                Node::App(op, a) if op == "store" && a[1] == key => return a[2].clone(),
                Node::App(op, a)
                    if op == "store"
                        && matches!((a[1].node(), key.node()), (Node::Bits(_), Node::Bits(_))) =>
                {
                    array = a[0].clone()
                }
                _ => return self.app(Sort::Bits(element), "select", vec![array, key]),
            }
        }
    }

    pub fn store(&mut self, mut array: Term, key: Term, value: Term) -> Term {
        let Sort::Array { index, element } = array.sort() else {
            panic!("expected array")
        };
        assert_eq!(key.sort(), Sort::Bits(index));
        assert_eq!(value.sort(), Sort::Bits(element));
        if let Node::App(op, a) = value.node()
            && op == "select"
            && a[0] == array
            && a[1] == key
        {
            return array;
        }
        if let Node::App(op, a) = array.node()
            && op == "store"
            && a[1] == key
        {
            array = a[0].clone();
        }
        if let (Node::ConstArray(a), Node::Bits(v)) = (array.node(), value.node())
            && a == v
        {
            return array;
        }
        if matches!(key.node(), Node::Bits(_))
            && matches!(array.node(), Node::App(op, _) if op == "store")
        {
            // Scan newest first. Distinct literal keys commute, but never
            // move a write across a symbolic key (which could alias it).
            let mut keys = HashSet::from([&key]);
            let mut writes = Vec::new();
            let mut base = &array;
            let mut shadowed = false;
            for _ in 0..32 {
                let Node::App(op, a) = base.node() else { break };
                if op != "store" || !matches!(a[1].node(), Node::Bits(_)) {
                    break;
                }
                if keys.insert(&a[1]) {
                    writes.push((&a[1], &a[2]));
                } else {
                    shadowed = true;
                }
                base = &a[0];
            }
            let full = index <= 4 && keys.len() == 1usize << index;
            if full
                && matches!(value.node(), Node::Bits(_))
                && writes.iter().all(|(_, v)| **v == value)
            {
                return self.const_array(index, value);
            }
            if shadowed || full || matches!(base.node(), Node::ConstArray(_)) {
                let mut out = if full && !matches!(base.node(), Node::ConstArray(_)) {
                    let zero = self.binary_literal("0".repeat(element as usize));
                    self.const_array(index, zero)
                } else {
                    base.clone()
                };
                let default = out.clone();
                for (k, v) in writes.into_iter().rev().chain([(&key, &value)]) {
                    if !matches!((default.node(), v.node()), (Node::ConstArray(a), Node::Bits(b)) if a == b)
                    {
                        out = self.app(out.sort(), "store", vec![out, k.clone(), v.clone()]);
                    }
                }
                return out;
            }
        }
        self.app(array.sort(), "store", vec![array, key, value])
    }

    pub fn bool_input(&mut self, name: String) -> BoolTerm {
        assert!(!name.is_empty() && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'));
        BoolTerm(self.intern(Sort::Bool, Node::Input(name)))
    }

    pub fn not(&mut self, a: BoolTerm) -> BoolTerm {
        if let Node::Bool(value) = *a.node() {
            return self.boolean(!value);
        }
        if let Some(inner) = a.negated_operand() {
            return BoolTerm(inner.clone());
        }
        self.bool_app("not", vec![a.into()])
    }

    pub fn and(&mut self, a: BoolTerm, b: BoolTerm) -> BoolTerm {
        self.bool_binary("and", a, b)
    }

    pub fn or(&mut self, a: BoolTerm, b: BoolTerm) -> BoolTerm {
        self.bool_binary("or", a, b)
    }

    fn bool_binary(&mut self, op: &str, a: BoolTerm, b: BoolTerm) -> BoolTerm {
        if a == b {
            return a;
        }
        for (x, y) in [(&a, &b), (&b, &a)] {
            if x.negated_operand() == Some(y.as_ref()) {
                return self.boolean(op == "or");
            }
            if let Node::Bool(value) = *x.node() {
                return if value == (op == "and") {
                    y.clone()
                } else {
                    x.clone()
                };
            }
        }
        self.bool_app(op, vec![a.into(), b.into()])
    }

    pub fn eq<T: Into<Term>>(&mut self, a: T, b: T) -> BoolTerm {
        let (a, b) = (a.into(), b.into());
        assert_eq!(a.sort(), b.sort());
        if a == b {
            return self.boolean(true);
        }
        match (a.node(), b.node()) {
            (Node::Bits(x), Node::Bits(y)) => return self.boolean(x == y),
            (Node::Bool(x), Node::Bool(y)) => return self.boolean(x == y),
            _ => {}
        }
        self.bool_app("=", vec![a, b])
    }

    pub fn ite<T>(&mut self, guard: BoolTerm, yes: T, no: T) -> T
    where
        T: Into<Term> + TryFrom<Term>,
        <T as TryFrom<Term>>::Error: std::fmt::Debug,
    {
        let (yes, no) = (yes.into(), no.into());
        assert_eq!(yes.sort(), no.sort());
        if yes == no {
            return T::try_from(yes).expect("ite preserves branch sort");
        }
        if let Node::Bool(value) = *guard.node() {
            return T::try_from(if value { yes } else { no }).expect("ite preserves branch sort");
        }
        T::try_from(self.app(yes.sort(), "ite", vec![guard.into(), yes, no]))
            .expect("ite preserves branch sort")
    }

    fn bool_app(&mut self, op: &str, args: Vec<Term>) -> BoolTerm {
        BoolTerm(self.app(Sort::Bool, op, args))
    }

    /// Ordered comparison of equal-width bit-vectors.
    pub(crate) fn bv_compare(&mut self, op: &str, a: Term, b: Term) -> BoolTerm {
        assert!(matches!(
            op,
            "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge"
        ));
        assert!(matches!(a.sort(), Sort::Bits(_)));
        assert_eq!(a.sort(), b.sort());
        if let (Node::Bits(x), Node::Bits(y)) = (a.node(), b.node()) {
            // Lexicographic order is unsigned order for equal-width binary
            // strings. Signed order differs only when the sign bits differ.
            let mut order = x.cmp(y);
            if op.starts_with("bvs") && x.as_bytes()[0] != y.as_bytes()[0] {
                order = order.reverse();
            }
            return self.boolean(match &op[3..] {
                "lt" => order.is_lt(),
                "le" => order.is_le(),
                "gt" => order.is_gt(),
                "ge" => order.is_ge(),
                _ => unreachable!(),
            });
        }
        self.bool_app(op, vec![a, b])
    }

    pub(crate) fn app(&mut self, sort: Sort, op: &str, args: Vec<Term>) -> Term {
        self.intern(sort, Node::App(op.into(), args))
    }

    /// Construct a bit-vector operation; Query validates the operator before FFI.
    pub fn bv(&mut self, op: &str, a: Term, b: Term) -> Term {
        assert_eq!(a.sort(), b.sort());
        assert!(matches!(a.sort(), Sort::Bits(_)));
        if let (Node::Bits(x), Node::Bits(y)) = (a.node(), b.node())
            && matches!(op, "bvand" | "bvor" | "bvxor")
        {
            let digits = x
                .bytes()
                .zip(y.bytes())
                .map(|(x, y)| {
                    let (x, y) = (x == b'1', y == b'1');
                    if match op {
                        "bvand" => x && y,
                        "bvor" => x || y,
                        _ => x ^ y,
                    } {
                        '1'
                    } else {
                        '0'
                    }
                })
                .collect();
            return self.binary_literal(digits);
        }
        if let (Node::Bits(x), Node::Bits(y)) = (a.node(), b.node())
            && let Some(bits) = literal_arithmetic(op, x, y)
        {
            return self.binary_literal(bits);
        }
        self.app(a.sort(), op, vec![a, b])
    }

    pub fn bv_not(&mut self, a: Term) -> Term {
        assert!(matches!(a.sort(), Sort::Bits(_)));
        if let Node::Bits(bits) = a.node() {
            return self.binary_literal(
                bits.bytes()
                    .map(|b| if b == b'0' { '1' } else { '0' })
                    .collect(),
            );
        }
        self.app(a.sort(), "bvnot", vec![a])
    }

    pub fn extract(&mut self, a: Term, high: u32, low: u32) -> Term {
        let (mut a, mut high, mut low) = (a, high, low);
        // A constant record field can share a packed word with symbolic fields.
        // Descend through concatenations without reading the unrelated lanes.
        while let Node::App(op, args) = a.node() {
            if op != "concat" {
                break;
            }
            let Sort::Bits(right) = args[1].sort() else {
                unreachable!()
            };
            if high < right {
                a = args[1].clone();
            } else if low >= right {
                a = args[0].clone();
                low -= right;
                high -= right;
            } else {
                break;
            }
        }
        let Sort::Bits(width) = a.sort() else {
            panic!("expected bit-vector")
        };
        assert!(low <= high && high < width);
        if low == 0 && high + 1 == width {
            return a;
        }
        if let Node::Bits(x) = a.node() {
            return self
                .binary_literal(x[(width - high - 1) as usize..(width - low) as usize].into());
        }
        self.app(
            Sort::Bits(high - low + 1),
            &format!("(_ extract {high} {low})"),
            vec![a],
        )
    }

    pub fn resize(&mut self, a: Term, width: u32, signed: bool) -> Term {
        let Sort::Bits(old) = a.sort() else {
            panic!("expected bit-vector")
        };
        assert!(width > 0);
        if old == width {
            a
        } else if old > width {
            self.extract(a, width - 1, 0)
        } else if let Node::Bits(x) = a.node() {
            let pad = if signed { &x[..1] } else { "0" };
            self.binary_literal(pad.repeat((width - old) as usize) + x)
        } else {
            self.app(
                Sort::Bits(width),
                &format!(
                    "(_ {} {})",
                    if signed { "sign_extend" } else { "zero_extend" },
                    width - old
                ),
                vec![a],
            )
        }
    }

    pub fn concat(&mut self, a: Term, b: Term) -> Term {
        let (Sort::Bits(a_width), Sort::Bits(b_width)) = (a.sort(), b.sort()) else {
            panic!("expected bit-vectors")
        };
        if let (Node::Bits(x), Node::Bits(y)) = (a.node(), b.node()) {
            return self.binary_literal(format!("{x}{y}"));
        }
        self.app(
            Sort::Bits(a_width.checked_add(b_width).expect("bit width overflow")),
            "concat",
            vec![a, b],
        )
    }

    pub fn is_ground(&self, roots: &[Term]) -> bool {
        let mut pending: Vec<_> = roots.iter().collect();
        let mut seen = std::collections::HashSet::new();
        while let Some(term) = pending.pop() {
            if !seen.insert(term) {
                continue;
            }
            match term.node() {
                Node::Input(_) => return false,
                Node::App(_, args) => pending.extend(args),
                _ => {}
            }
        }
        true
    }
}

/// Fold closed bit-vector arithmetic at its declared width. Nonliteral operands
/// still use exactly the same SMT operators; SV X/Z handling is above this layer.
fn literal_arithmetic(op: &str, x: &str, y: &str) -> Option<String> {
    use num_bigint::BigInt;
    let width = x.len();
    let modulus = BigInt::from(1) << width;
    let decode = |bits: &str, signed: bool| {
        let n = BigInt::parse_bytes(bits.as_bytes(), 2).unwrap();
        if signed && bits.starts_with('1') {
            n - &modulus
        } else {
            n
        }
    };
    let signed = matches!(op, "bvsdiv" | "bvsrem" | "bvashr");
    let a = decode(x, signed);
    let b = decode(y, signed && op != "bvashr");
    let value = match op {
        "bvadd" => a + b,
        "bvsub" => a - b,
        "bvmul" => a * b,
        "bvudiv" | "bvsdiv" if b != BigInt::from(0) => a / b,
        "bvurem" | "bvsrem" if b != BigInt::from(0) => a % b,
        "bvshl" | "bvlshr" | "bvashr" => {
            let shift = usize::try_from(b).unwrap_or(width).min(width);
            if op == "bvshl" {
                a << shift
            } else {
                a >> shift
            }
        }
        _ => return None,
    };
    let bits = (value & (modulus - BigInt::from(1))).to_str_radix(2);
    Some(format!("{bits:0>width$}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn array_rewrites_preserve_symbolic_aliases() {
        let mut f = Formula::default();
        let a = f.array_input("a".into(), 2, 8);
        let k = f.input("k".into(), 2);
        let j = f.input("j".into(), 2);
        let i = f.bits(2, 1);
        let other = f.bits(2, 2);
        let old = f.select(a.clone(), k.clone());
        assert_eq!(f.store(a.clone(), k.clone(), old), a);
        let one = f.bits(8, 1);
        let two = f.bits(8, 2);
        let c = f.const_array(2, one.clone());
        assert_eq!(f.select(c, j.clone()), one);
        let stored = f.store(a.clone(), k.clone(), one.clone());
        assert_eq!(f.select(stored.clone(), k.clone()), one);
        assert_ne!(f.select(stored.clone(), j.clone()), f.select(a.clone(), j));
        assert_eq!(
            f.store(stored, k.clone(), two.clone()),
            f.store(a.clone(), k, two)
        );
        let stored = f.store(a.clone(), i, one);
        assert_eq!(f.select(stored, other.clone()), f.select(a, other));
    }

    #[test]
    fn shadowed_literal_write_drops_across_distinct_keys_without_covering_domain() {
        let mut f = Formula::default();
        let base = f.array_input("base".into(), 5, 8);
        let k = f.bits(5, 1);
        let j = f.bits(5, 2);
        let old = f.input("old".into(), 8);
        let v = f.input("v".into(), 8);
        let w = f.input("w".into(), 8);
        let first = f.store(base.clone(), k.clone(), old);
        let both = f.store(first, j.clone(), w.clone());
        let only_j = f.store(base, j, w);
        assert_eq!(f.store(both, k.clone(), v.clone()), f.store(only_j, k, v));
    }

    #[test]
    fn literal_writes_forget_only_shadowed_keys_and_fully_covered_bases() {
        let mut f = Formula::default();
        for width in [1, 2] {
            let base = f.array_input("base".into(), width, 320);
            let dead = f.input("overwritten".into(), 320);
            let mut array = base.clone();
            let mut values = Vec::new();
            for i in 0..1 << width {
                let k = f.bits(width, i);
                let v = f.input(format!("lane_{i}"), 320);
                values.push(v.clone());
                array = f.store(array, k, if i == 0 { dead.clone() } else { v });
                assert_eq!(
                    reachable(std::slice::from_ref(&array)).contains(&&base),
                    i + 1 != 1 << width
                );
            }
            let k = f.bits(width, 0);
            array = f.store(array, k, values[0].clone());
            let nodes = reachable(std::slice::from_ref(&array));
            assert!(!nodes.contains(&&dead));
            assert!(
                nodes
                    .iter()
                    .any(|t| matches!(t.node(), Node::ConstArray(_)))
            );
            for (i, v) in values.into_iter().enumerate() {
                let k = f.bits(width, i as u64);
                assert_eq!(f.select(array.clone(), k), v);
            }
            let ones = f.ones(320);
            let zero = f.bits(320, 0);
            let mut uniform = f.const_array(width, zero);
            for i in 0..1 << width {
                let k = f.bits(width, i);
                uniform = f.store(uniform, k, ones.clone());
            }
            assert_eq!(uniform, f.const_array(width, ones));
        }
    }

    #[test]
    fn deep_shared_graphs_are_reclaimed_without_recursive_drop() {
        const CHILD: &str = "VIGIL_INTERN_RECLAIM_TEST";
        if std::env::var_os(CHILD).is_none() {
            // Isolate the interner population from other concurrently running tests.
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "symbolic::formula::tests::deep_shared_graphs_are_reclaimed_without_recursive_drop"])
                .env(CHILD, "1")
                .output().unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        let baseline = ArcIntern::<Expression>::num_objects_interned();
        let mut f = Formula::default();
        let one = f.bits(32, 1);
        let mut root = f.input("leaf".into(), 32);
        for _ in 0..40_000 {
            root = f.bv("bvadd", root, one.clone());
        }
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(5));
        let threads: Vec<_> = (0..4)
            .map(|_| {
                let root = root.clone();
                let barrier = barrier.clone();
                std::thread::Builder::new()
                    .stack_size(128 * 1024)
                    .spawn(move || {
                        barrier.wait();
                        drop(root);
                    })
                    .unwrap()
            })
            .collect();
        drop(root);
        drop(one);
        barrier.wait();
        for thread in threads {
            thread.join().unwrap();
        }
        assert_eq!(ArcIntern::<Expression>::num_objects_interned(), baseline);
    }
}
