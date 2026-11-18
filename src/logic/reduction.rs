//! Agent certificates for conservative history extensions and reactivity reduction.
//! Equivalence is checked on all AP traces with the declared history recurrences.
use super::ltl::{Binary as B, Ltl, Unary as U};
use super::reactivity::{self, Clause};
use super::spot::Spot;
use crate::solver::Status;
use crate::symbolic::formula::{BoolTerm, Formula};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proposal {
    #[serde(default)]
    pub histories: Vec<HistoryProposal>,
    pub target: String,
    pub assumptions: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HistoryProposal {
    pub name: String,
    pub initial: bool,
    pub update: String,
}

pub use super::Contract;

#[derive(Clone, Debug)]
pub(super) struct History {
    pub name: String,
    pub initial: bool,
    pub update: Ltl,
}

/// Constructible only after checking the recurrences and both logical equivalences.
/// This token certifies a logical reduction, never an RTL property proof.
#[derive(Debug)]
pub struct CheckedReduction {
    pub(super) histories: Vec<History>,
    atoms: BTreeSet<String>,
    original: Contract,
    target: Ltl,
    assumptions: Ltl,
    target_plan: Vec<Clause>,
    assumption_plan: Vec<Clause>,
}

impl CheckedReduction {
    pub fn describe(&self) -> serde_json::Value {
        let clauses = |plan: &[Clause]| {
            plan.iter()
                .map(|c| {
                    serde_json::json!({
                        "name":c.name,"formula":c.formula.to_string(),
                        "negated_formula":c.negated().expect("checked reactivity clause").to_string()
                    })
                })
                .collect::<Vec<_>>()
        };
        serde_json::json!({
            "component":"logical_reduction","reduction_validated":true,"property_proved":false,
            "reduced_target":self.target.to_string(),"reduced_temporal_assumptions":self.assumptions.to_string(),
            "target_clauses":clauses(&self.target_plan),"assumption_clauses":clauses(&self.assumption_plan),
            "histories":self.histories().map(|(name,initial,update)|serde_json::json!({
                "name":name,"initial":initial,"update":update.to_string()
            })).collect::<Vec<_>>()
        })
    }
    pub fn original(&self) -> &Contract {
        &self.original
    }
    pub fn target(&self) -> &Ltl {
        &self.target
    }
    pub fn assumptions(&self) -> &Ltl {
        &self.assumptions
    }
    pub fn target_plan(&self) -> &[Clause] {
        &self.target_plan
    }
    pub fn assumption_plan(&self) -> &[Clause] {
        &self.assumption_plan
    }
    pub fn atoms(&self) -> &BTreeSet<String> {
        &self.atoms
    }
    pub fn histories(&self) -> impl Iterator<Item = (&str, bool, &Ltl)> {
        self.histories
            .iter()
            .map(|h| (h.name.as_str(), h.initial, &h.update))
    }
}

pub fn check(
    original: &Contract,
    proposal: &Proposal,
    spot: &Spot,
) -> Result<CheckedReduction, String> {
    let atoms = original.atoms();
    let mut names = atoms.clone();
    let mut histories = Vec::new();
    for h in &proposal.histories {
        if h.name.parse::<Ltl>()? != Ltl::Atom(h.name.clone()) || !names.insert(h.name.clone()) {
            return Err(format!("duplicate or invalid history name: {}", h.name));
        }
        histories.push(History {
            name: h.name.clone(),
            initial: h.initial,
            update: h.update.parse()?,
        });
    }
    for h in &histories {
        if !h.update.is_state() || !h.update.atoms().is_subset(&names) {
            return Err(format!(
                "{}: update must be Boolean over original AP and histories",
                h.name
            ));
        }
    }
    let target: Ltl = proposal.target.parse()?;
    let assumptions: Ltl = proposal.assumptions.parse()?;
    let target_plan = reactivity::plan(&target)?;
    let assumption_plan = reactivity::plan(&assumptions)?;
    let extension = history_extension(&histories);
    for (label, proposed, fixed) in [
        ("target", &target, &original.target),
        ("assumptions", &assumptions, &original.assumptions),
    ] {
        if !proposed.atoms().is_subset(&names) {
            return Err(format!("{label}: unknown proposition"));
        }
        if !fixed.is_future() || !proposed.is_future() {
            return Err(format!(
                "{label}: equivalence requires future-only formulas"
            ));
        }
        // TODO: Add purpose-specific entailment: for proofs require reduced
        // target => original and original premises => reduced premises; reverse
        // the relevant directions for counterexample transport. Until then,
        // require equivalence independently for both target and premises.
        for (left, right) in [(fixed, proposed), (proposed, fixed)] {
            let query = Ltl::binary(
                B::And,
                extension.clone(),
                Ltl::binary(B::And, left.clone(), right.clone().negated()),
            );
            let status = spot.check(&query)?;
            if status != Status::Unsat {
                return Err(format!(
                    "{label}: logical equivalence not established ({status:?})"
                ));
            }
        }
    }
    Ok(CheckedReduction {
        histories,
        atoms,
        original: original.clone(),
        target,
        assumptions,
        target_plan,
        assumption_plan,
    })
}

/// Total deterministic Boolean recurrences have exactly one extension for
/// every original AP trace. All right-hand sides read the same CURRENT state;
/// neither initial conditions nor synchronous updates may be dropped.
/// NOTE: Encode memory of past samples in future LTL to use Spot's
/// infinite-word checker directly. The recurrence defines the history's
/// meaning; equivalence checks its use, not a second past-LTL annotation.
fn history_extension(histories: &[History]) -> Ltl {
    histories.iter().fold(Ltl::Constant(true), |relation, h| {
        let atom = Ltl::Atom(h.name.clone());
        let initial = if h.initial {
            atom.clone()
        } else {
            atom.clone().negated()
        };
        let update = Ltl::unary(
            U::Always,
            Ltl::unary(U::Next, atom).equivalent(h.update.clone()),
        );
        Ltl::binary(B::And, relation, Ltl::binary(B::And, initial, update))
    })
}

pub(super) fn evaluate(
    f: &Ltl,
    formula: &mut Formula,
    values: &BTreeMap<String, BoolTerm>,
) -> Result<BoolTerm, String> {
    Ok(match f {
        Ltl::Constant(x) => formula.boolean(*x),
        Ltl::Atom(x) => values
            .get(x)
            .ok_or_else(|| format!("unbound proposition {x}"))?
            .clone(),
        Ltl::Unary(U::Not, x) => {
            let x = evaluate(x, formula, values)?;
            formula.not(x)
        }
        Ltl::Binary(op @ (B::And | B::Or), a, b) => {
            let a = evaluate(a, formula, values)?;
            let b = evaluate(b, formula, values)?;
            if *op == B::And {
                formula.and(a, b)
            } else {
                formula.or(a, b)
            }
        }
        _ => return Err("expected state predicate, found temporal operator".into()),
    })
}
