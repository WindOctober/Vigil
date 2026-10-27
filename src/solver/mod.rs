//! Native bit-vector solver portfolio. SMT-LIB text is not part of the interface.

mod native;
mod portfolio;
mod query;
mod worker;

#[cfg(test)]
mod tests;

use serde::{Deserialize, Serialize};
use std::time::Duration;

pub use portfolio::{Config, Portfolio};
pub use query::Query;
pub use worker::worker_main;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Error(pub String);
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Error {}
pub type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Backend {
    Bitwuzla,
    Cvc5,
    Z3,
}
impl Backend {
    pub const ALL: [Self; 3] = [Self::Bitwuzla, Self::Cvc5, Self::Z3];
    pub fn name(self) -> &'static str {
        match self {
            Self::Bitwuzla => "bitwuzla",
            Self::Cvc5 => "cvc5",
            Self::Z3 => "z3",
        }
    }
    pub fn from_name(name: &str) -> Result<Self> {
        Self::ALL
            .into_iter()
            .find(|b| b.name() == name)
            .ok_or_else(|| Error("unknown solver backend".into()))
    }
    pub(crate) fn code(self) -> u8 {
        match self {
            Self::Bitwuzla => 0,
            Self::Cvc5 => 1,
            Self::Z3 => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Status {
    Sat,
    Unsat,
    Unknown,
    Timeout,
    Cancelled,
    Error,
}
impl Status {
    pub fn is_definite(self) -> bool {
        matches!(self, Self::Sat | Self::Unsat)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelValue {
    Bool(bool),
    /// Most-significant-first, exactly the observed term's width.
    Bits(String),
}

#[derive(Clone, Debug)]
pub struct Attempt {
    pub backend: Backend,
    pub status: Status,
    pub version: String,
    pub diagnostic: String,
    pub model: Vec<ModelValue>,
    pub elapsed: Duration,
    pub pid: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct Answer {
    /// Sat / Unsat on a definite answer; otherwise Unknown.
    pub status: Status,
    pub winner: Option<Backend>,
    /// In the query's observation order; empty unless SAT.
    pub model: Vec<ModelValue>,
    pub attempts: Vec<Attempt>,
}
