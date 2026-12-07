//! Native bit-vector solver portfolio. SMT-LIB text is not part of the interface.

mod cache;
mod native;
mod portfolio;
mod query;
mod worker;

#[cfg(test)]
mod tests;

use serde::{Deserialize, Serialize};
use std::time::Duration;

pub(crate) use cache::digest;
pub use cache::{CacheStats, SolverCache};
pub(crate) use native::ffi::Op;
pub use portfolio::{Config, Portfolio};
pub use query::Query;
pub(crate) use query::path;
pub(crate) use query::{operation, validate_args};
pub(crate) const MAX_BIT_WIDTH: u32 = 16_777_216;
pub(crate) const RSS_LIMIT_DIAGNOSTIC: &str = "solver worker exceeded RSS limit";
pub use worker::{worker_main, worker_pool_main};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Error(pub String);
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Error {}
impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Self(e.to_string())
    }
}
pub type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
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
    pub smt2: Option<std::path::PathBuf>,
    /// Sat / Unsat on a definite answer; otherwise Unknown.
    pub status: Status,
    pub winner: Option<Backend>,
    /// In the query's observation order; empty unless SAT.
    pub model: Vec<ModelValue>,
    pub attempts: Vec<Attempt>,
}
impl Answer {
    pub fn memory_limited(&self) -> bool {
        !self.status.is_definite()
            && self
                .attempts
                .iter()
                .any(|a| a.diagnostic.starts_with(RSS_LIMIT_DIAGNOSTIC))
    }

    pub fn memory_limit_reason(&self) -> Option<&str> {
        self.memory_limited().then(|| {
            self.attempts
                .iter()
                .find(|a| a.diagnostic.starts_with(RSS_LIMIT_DIAGNOSTIC))
                .map_or(RSS_LIMIT_DIAGNOSTIC, |a| a.diagnostic.as_str())
        })
    }
}
