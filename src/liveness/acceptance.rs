//! Generalized Rabin terms: Fin(B) & Inf(E_1) & ... & Inf(E_k).
//! Predicates denote definite satisfaction; complements include X/Z failures.
//! See https://spot.lre.epita.fr/concepts.html#acceptance-condition.
use super::normalize::{Formula, Predicate};

/// One disjunct of the negated specification. All sets concern the SAME run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Acceptance<P> {
    /// Visits to this set must eventually cease. Empty disjunction is false.
    pub fin: P,
    /// Each set must recur independently; simultaneous visits are not required.
    pub inf: Vec<P>,
}

pub type RabinTerm = Acceptance<Predicate>;

impl Acceptance<Predicate> {
    /// HOA acceptance syntax; set 0 is B, sets 1..=k are the Inf events.
    pub fn acceptance_formula(&self) -> String {
        std::iter::once("Fin(0)".to_owned())
            .chain((1..=self.inf.len()).map(|i| format!("Inf({i})")))
            .collect::<Vec<_>>()
            .join(" & ")
    }

    pub fn formula(&self) -> Formula {
        Formula::And(
            std::iter::once(Formula::EventuallyAlways(self.fin.negated()))
                .chain(self.inf.iter().cloned().map(Formula::InfinitelyOften))
                .collect(),
        )
    }

    pub fn unrestricted_region(&self) -> bool {
        matches!(&self.fin, Predicate::Or(xs) if xs.is_empty())
    }
}
