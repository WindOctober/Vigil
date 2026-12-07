//! Propositional LTL with past, independent of RTL types and solver terms.
//! Atoms mean definite satisfaction of host-bound predicates. Negation here is
//! Boolean complementation, not SystemVerilog's four-state logical negation.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Unary {
    Not,
    Next,
    Eventually,
    Always,
    Yesterday,
    WeakYesterday,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Binary {
    And,
    Or,
    Until,
    Release,
    Since,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Ltl {
    Constant(bool),
    Atom(String),
    Unary(Unary, Box<Self>),
    Binary(Binary, Box<Self>, Box<Self>),
    /// Host-exported sequence; never accepted by the proposal parser.
    Sequence(Box<super::sequence::Sequence>),
}

impl Ltl {
    pub fn unary(op: Unary, value: Self) -> Self {
        Self::Unary(op, Box::new(value))
    }

    pub fn binary(op: Binary, left: Self, right: Self) -> Self {
        Self::Binary(op, Box::new(left), Box::new(right))
    }

    pub fn negated(self) -> Self {
        Self::unary(Unary::Not, self)
    }

    pub fn implies(self, other: Self) -> Self {
        Self::binary(Binary::Or, self.negated(), other)
    }

    pub fn equivalent(self, other: Self) -> Self {
        Self::binary(
            Binary::And,
            self.clone().implies(other.clone()),
            other.implies(self),
        )
    }

    pub fn atoms(&self) -> BTreeSet<String> {
        match self {
            Self::Constant(_) => BTreeSet::new(),
            Self::Atom(name) => BTreeSet::from([name.clone()]),
            Self::Unary(_, x) => x.atoms(),
            Self::Binary(_, a, b) => a.atoms().union(&b.atoms()).cloned().collect(),
            Self::Sequence(s) => s.operands().flat_map(Self::atoms).collect(),
        }
    }

    /// Simultaneous substitution: replacement formulas are not substituted again.
    pub fn substitute(&self, values: &BTreeMap<String, Self>) -> Self {
        match self {
            Self::Atom(name) => values.get(name).unwrap_or(self).clone(),
            Self::Constant(_) => self.clone(),
            Self::Unary(op, x) => Self::unary(*op, x.substitute(values)),
            Self::Binary(op, a, b) => Self::binary(*op, a.substitute(values), b.substitute(values)),
            Self::Sequence(s) => Self::Sequence(Box::new(s.map(|x| x.substitute(values)))),
        }
    }

    pub fn is_state(&self) -> bool {
        match self {
            Self::Atom(_) | Self::Constant(_) => true,
            Self::Unary(Unary::Not, x) => x.is_state(),
            Self::Binary(Binary::And | Binary::Or, a, b) => a.is_state() && b.is_state(),
            _ => false,
        }
    }

    pub fn is_future(&self) -> bool {
        match self {
            Self::Atom(_) | Self::Constant(_) => true,
            Self::Unary(Unary::Yesterday | Unary::WeakYesterday, _)
            | Self::Binary(Binary::Since, _, _) => false,
            Self::Unary(_, x) => x.is_future(),
            Self::Binary(_, a, b) => a.is_future() && b.is_future(),
            Self::Sequence(s) => s.operands().all(Self::is_future),
        }
    }
}

impl fmt::Display for Ltl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Constant(x) => f.write_str(if *x { "True" } else { "False" }),
            Self::Atom(x) => f.write_str(x),
            Self::Sequence(s) => s.fmt(f),
            Self::Unary(op, x) => {
                let op = match op {
                    Unary::Not => "!",
                    Unary::Next => "X",
                    Unary::Eventually => "F",
                    Unary::Always => "G",
                    Unary::Yesterday => "Y",
                    Unary::WeakYesterday => "Z",
                };
                write!(f, "({op} {x})")
            }
            Self::Binary(op, a, b) => {
                let op = match op {
                    Binary::And => "&",
                    Binary::Or => "|",
                    Binary::Until => "U",
                    Binary::Release => "R",
                    Binary::Since => "S",
                };
                write!(f, "({a} {op} {b})")
            }
        }
    }
}

impl FromStr for Ltl {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        let mut tokens = Vec::new();
        let mut rest = text.trim();
        while !rest.is_empty() {
            let len = if let Some(op) = ["<->", "->", "&&", "||"]
                .into_iter()
                .find(|s| rest.starts_with(s))
            {
                op.len()
            } else if rest.starts_with(['(', ')', '!', '&', '|']) {
                1
            } else {
                let len = rest
                    .bytes()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                    .count();
                if len == 0 || rest.as_bytes()[0].is_ascii_digit() {
                    return Err(format!("invalid LTL token near {rest:?}"));
                }
                len
            };
            tokens.push(&rest[..len]);
            rest = rest[len..].trim_start();
        }
        let mut parser = Parser { tokens, index: 0 };
        let formula = parser.expression(0, 0)?;
        if parser.index != parser.tokens.len() {
            return Err(format!("unexpected token {}", parser.tokens[parser.index]));
        }
        Ok(formula)
    }
}

struct Parser<'a> {
    tokens: Vec<&'a str>,
    index: usize,
}

impl Parser<'_> {
    fn take(&mut self) -> Result<&str, String> {
        let token = self
            .tokens
            .get(self.index)
            .copied()
            .ok_or("expected LTL expression")?;
        self.index += 1;
        Ok(token)
    }

    // Output is fully parenthesized, so the external parser's precedence is
    // never relied upon when passing checked formulas to Spot.
    fn expression(&mut self, min: u8, depth: usize) -> Result<Ltl, String> {
        if depth > 128 {
            return Err("LTL nesting exceeds 128".into());
        }
        let token = self.take()?.to_owned();
        let mut left = match token.as_str() {
            "(" => {
                let x = self.expression(0, depth + 1)?;
                if self.take()? != ")" {
                    return Err("expected ')'".into());
                }
                x
            }
            "True" | "true" => Ltl::Constant(true),
            "False" | "false" => Ltl::Constant(false),
            "!" | "X" | "F" | "G" | "Y" | "Z" | "O" | "H" => {
                let x = self.expression(60, depth + 1)?;
                match token.as_str() {
                    "O" => Ltl::binary(Binary::Since, Ltl::Constant(true), x),
                    "H" => Ltl::binary(Binary::Since, Ltl::Constant(true), x.negated()).negated(),
                    _ => Ltl::unary(
                        match token.as_str() {
                            "!" => Unary::Not,
                            "X" => Unary::Next,
                            "F" => Unary::Eventually,
                            "G" => Unary::Always,
                            "Y" => Unary::Yesterday,
                            "Z" => Unary::WeakYesterday,
                            _ => unreachable!(),
                        },
                        x,
                    ),
                }
            }
            ")" | "&" | "&&" | "|" | "||" | "->" | "<->" | "U" | "R" | "S" | "T" => {
                return Err(format!("unexpected token {token}"));
            }
            _ => Ltl::Atom(token),
        };
        while let Some(&op) = self.tokens.get(self.index) {
            let power = match op {
                "|" | "||" => 20,
                "&" | "&&" => 30,
                "->" | "<->" => 40,
                "U" | "R" | "S" | "T" => 50,
                _ => break,
            };
            if power < min {
                break;
            }
            self.index += 1;
            let right = self.expression(power + 1, depth + 1)?;
            left = match op {
                "->" => left.implies(right),
                "<->" => left.equivalent(right),
                "T" => Ltl::binary(Binary::Since, left.negated(), right.negated()).negated(),
                _ => Ltl::binary(
                    match op {
                        "|" | "||" => Binary::Or,
                        "&" | "&&" => Binary::And,
                        "U" => Binary::Until,
                        "R" => Binary::Release,
                        "S" => Binary::Since,
                        _ => unreachable!(),
                    },
                    left,
                    right,
                ),
            };
        }
        Ok(left)
    }
}
