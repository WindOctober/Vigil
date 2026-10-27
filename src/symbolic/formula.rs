//! Hash-consed, quantifier-free Bool / bit-vector formulas. No SMT dependency.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt::{Display, Formatter, Write};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum Sort {
    Bool,
    Bits(u32),
}

/// An arena-local handle. Terms from different arenas must not be mixed.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Term(pub(crate) usize);

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "t{}", self.0)
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub(crate) enum Node {
    Input(String),
    Bool(bool),
    Bits(String),
    App(String, Vec<Term>),
}

#[derive(Clone, Debug, Default)]
pub struct Formula {
    pub(crate) nodes: Vec<(Sort, Node)>,
    interned: HashMap<(Sort, Node), Term>,
}

impl Formula {
    /// Reachable shared definitions in topological order, for inspection only.
    pub fn describe(&self, roots: &[Term]) -> String {
        let mut live = std::collections::BTreeSet::new();
        let mut pending = roots.to_vec();
        while let Some(term) = pending.pop() {
            if live.insert(term.0)
                && let Node::App(_, args) = &self.nodes[term.0].1
            {
                pending.extend(args);
            }
        }
        let mut out = String::new();
        for id in live {
            let (sort, node) = &self.nodes[id];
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
            writeln!(out, "{}: {sort:?} = {expression}", Term(id)).unwrap();
        }
        out
    }
    fn intern(&mut self, sort: Sort, node: Node) -> Term {
        let key = (sort, node);
        if let Some(&id) = self.interned.get(&key) {
            return id;
        }
        let id = Term(self.nodes.len());
        self.nodes.push(key.clone());
        self.interned.insert(key, id);
        id
    }

    pub fn sort(&self, term: Term) -> Sort {
        self.nodes[term.0].0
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
        assert!(width > 0 && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'));
        self.intern(Sort::Bits(width), Node::Input(name))
    }

    pub fn not(&mut self, a: Term) -> Term {
        assert_eq!(self.sort(a), Sort::Bool);
        if let Node::Bool(value) = self.nodes[a.0].1 {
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
        assert_eq!(self.sort(a), Sort::Bool);
        assert_eq!(self.sort(b), Sort::Bool);
        if a == b {
            return a;
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Node::Bool(value) = self.nodes[x.0].1 {
                return if value == (op == "and") { y } else { x };
            }
        }
        self.app(Sort::Bool, op, vec![a, b])
    }

    pub fn eq(&mut self, a: Term, b: Term) -> Term {
        assert_eq!(self.sort(a), self.sort(b));
        if a == b {
            return self.boolean(true);
        }
        match (&self.nodes[a.0].1, &self.nodes[b.0].1) {
            (Node::Bits(x), Node::Bits(y)) => return self.boolean(x == y),
            (Node::Bool(x), Node::Bool(y)) => return self.boolean(x == y),
            _ => {}
        }
        self.app(Sort::Bool, "=", vec![a, b])
    }

    pub fn ite(&mut self, guard: Term, yes: Term, no: Term) -> Term {
        assert_eq!(self.sort(guard), Sort::Bool);
        assert_eq!(self.sort(yes), self.sort(no));
        if yes == no {
            return yes;
        }
        if let Node::Bool(value) = self.nodes[guard.0].1 {
            return if value { yes } else { no };
        }
        self.app(self.sort(yes), "ite", vec![guard, yes, no])
    }

    pub(crate) fn app(&mut self, sort: Sort, op: &str, args: Vec<Term>) -> Term {
        self.intern(sort, Node::App(op.into(), args))
    }

    /// Construct a bit-vector operation; Query validates the operator before FFI.
    pub fn bv(&mut self, op: &str, a: Term, b: Term) -> Term {
        assert_eq!(self.sort(a), self.sort(b));
        assert!(matches!(self.sort(a), Sort::Bits(_)));
        if let (Node::Bits(x), Node::Bits(y)) = (&self.nodes[a.0].1, &self.nodes[b.0].1)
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
        self.app(self.sort(a), op, vec![a, b])
    }

    pub fn bv_not(&mut self, a: Term) -> Term {
        if let Node::Bits(bits) = &self.nodes[a.0].1 {
            return self.binary_literal(
                bits.bytes()
                    .map(|b| if b == b'0' { '1' } else { '0' })
                    .collect(),
            );
        }
        self.app(self.sort(a), "bvnot", vec![a])
    }

    pub fn extract(&mut self, a: Term, high: u32, low: u32) -> Term {
        let Sort::Bits(width) = self.sort(a) else {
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
        let Sort::Bits(old) = self.sort(a) else {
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
        let (Sort::Bits(a_width), Sort::Bits(b_width)) = (self.sort(a), self.sort(b)) else {
            panic!("expected bit-vectors")
        };
        self.app(
            Sort::Bits(a_width.checked_add(b_width).expect("bit width overflow")),
            "concat",
            vec![a, b],
        )
    }

    pub fn is_ground(&self, roots: &[Term]) -> bool {
        let mut pending = roots.to_vec();
        let mut seen = std::collections::HashSet::new();
        while let Some(term) = pending.pop() {
            if !seen.insert(term) {
                continue;
            }
            match &self.nodes[term.0].1 {
                Node::Input(_) => return false,
                Node::App(_, args) => pending.extend(args),
                _ => {}
            }
        }
        true
    }
}
