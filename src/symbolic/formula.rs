//! Hash-consed, quantifier-free Bool / bit-vector formulas. No SMT dependency.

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
}

/// An owned, immutable expression. Cloning shares the node and its descendants.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Term(ArcIntern<Expression>);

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
    /// Simultaneous, sort-preserving substitution. Replacements are not recursively
    /// substituted; untouched inputs retain their original namespaces.
    pub(crate) fn substitute(
        &mut self,
        roots: &[Term],
        replacements: &HashMap<Term, Term>,
    ) -> Vec<Term> {
        for (old, new) in replacements {
            assert_eq!(old.sort(), new.sort());
        }
        let mut mapped: HashMap<Term, Term> = HashMap::new();
        for term in reachable(roots) {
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
        roots.iter().map(|r| mapped[r].clone()).collect()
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

    pub fn boolean(&mut self, value: bool) -> Term {
        self.intern(Sort::Bool, Node::Bool(value))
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

    pub fn bool_input(&mut self, name: String) -> Term {
        assert!(!name.is_empty() && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'));
        self.intern(Sort::Bool, Node::Input(name))
    }

    pub fn not(&mut self, a: Term) -> Term {
        assert_eq!(a.sort(), Sort::Bool);
        if let Node::Bool(value) = *a.node() {
            return self.boolean(!value);
        }
        self.app(Sort::Bool, "not", vec![a])
    }

    pub fn and(&mut self, a: Term, b: Term) -> Term {
        self.bool_binary("and", a, b)
    }

    pub fn or(&mut self, a: Term, b: Term) -> Term {
        self.bool_binary("or", a, b)
    }

    fn bool_binary(&mut self, op: &str, a: Term, b: Term) -> Term {
        assert_eq!(a.sort(), Sort::Bool);
        assert_eq!(b.sort(), Sort::Bool);
        if a == b {
            return a;
        }
        for (x, y) in [(&a, &b), (&b, &a)] {
            if let Node::Bool(value) = *x.node() {
                return if value == (op == "and") {
                    y.clone()
                } else {
                    x.clone()
                };
            }
        }
        self.app(Sort::Bool, op, vec![a, b])
    }

    pub fn eq(&mut self, a: Term, b: Term) -> Term {
        assert_eq!(a.sort(), b.sort());
        if a == b {
            return self.boolean(true);
        }
        match (a.node(), b.node()) {
            (Node::Bits(x), Node::Bits(y)) => return self.boolean(x == y),
            (Node::Bool(x), Node::Bool(y)) => return self.boolean(x == y),
            _ => {}
        }
        self.app(Sort::Bool, "=", vec![a, b])
    }

    pub fn ite(&mut self, guard: Term, yes: Term, no: Term) -> Term {
        assert_eq!(guard.sort(), Sort::Bool);
        assert_eq!(yes.sort(), no.sort());
        if yes == no {
            return yes;
        }
        if let Node::Bool(value) = *guard.node() {
            return if value { yes } else { no };
        }
        self.app(yes.sort(), "ite", vec![guard, yes, no])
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
        self.app(a.sort(), op, vec![a, b])
    }

    pub fn bv_not(&mut self, a: Term) -> Term {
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
        let Sort::Bits(width) = a.sort() else {
            panic!("expected bit-vector")
        };
        assert!(low <= high && high < width);
        if low == 0 && high + 1 == width {
            return a;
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

#[cfg(test)]
mod tests {
    use super::*;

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
        let mut root = one.clone();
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
