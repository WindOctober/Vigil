//! Agent certificates for conservative history extensions and reactivity reduction.
//! Equivalence is checked on all AP traces with the declared history recurrences.
use super::ltl::{Binary as B, Ltl, Unary as U};
use super::reactivity::{self, Clause};
use super::spot::TemporalChecker;
use crate::solver::Status;
use crate::symbolic::formula::{BoolTerm, Formula};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
mod groups;
mod premises;
pub use groups::{Group, Groups};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proposal {
    #[serde(default)]
    pub histories: Vec<HistoryProposal>,
    pub target: String,
    pub assumptions: String,
    #[serde(default)]
    pub groups: Groups,
    #[serde(default)]
    pub clock_assumptions: Vec<ClockAssumptionProposal>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClockAssumptionProposal {
    pub clock: String,
    #[serde(default)]
    pub histories: Vec<HistoryProposal>,
    pub assumptions: String,
    #[serde(default)]
    pub groups: Option<Vec<Group>>,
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
pub struct History {
    pub name: String,
    pub initial: bool,
    pub update: Ltl,
}

/// Constructible only after checking the recurrences and both logical equivalences.
/// This token certifies a logical reduction, never an RTL property proof.
#[derive(Debug)]
pub struct CheckedReduction {
    domain: CheckedDomain,
    original: Contract,
    target: Ltl,
    target_plan: Vec<Clause>,
    clock_assumptions: Vec<CheckedClockAssumption>,
}

#[derive(Debug)]
pub struct CheckedClockAssumption {
    clock: String,
    domain: CheckedDomain,
}
impl CheckedClockAssumption {
    pub fn clock(&self) -> &str {
        &self.clock
    }
}
/// Checked bindings and premise reduction of one sampling word.
#[derive(Debug)]
pub struct CheckedDomain {
    pub(super) histories: Vec<History>,
    pub(super) folded: Vec<History>,
    atoms: BTreeSet<String>,
    assumptions: Ltl,
    assumption_plan: Vec<Clause>,
}
impl std::ops::Deref for CheckedReduction {
    type Target = CheckedDomain;
    fn deref(&self) -> &CheckedDomain {
        &self.domain
    }
}
impl std::ops::Deref for CheckedClockAssumption {
    type Target = CheckedDomain;
    fn deref(&self) -> &CheckedDomain {
        &self.domain
    }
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
            "clock_assumptions":self.clock_assumptions.iter().map(|d|serde_json::json!({"clock":d.clock,"reduced_temporal_assumptions":d.assumptions.to_string(),"assumption_clauses":clauses(&d.assumption_plan),"histories":d.describe_histories()})).collect::<Vec<_>>(),
            "histories":self.describe_histories()
        })
    }
    pub fn original(&self) -> &Contract {
        &self.original
    }
    pub fn target(&self) -> &Ltl {
        &self.target
    }
    pub fn target_plan(&self) -> &[Clause] {
        &self.target_plan
    }
    pub fn clock_assumptions(&self) -> &[CheckedClockAssumption] {
        &self.clock_assumptions
    }
}
impl CheckedDomain {
    pub(super) fn describe_histories(&self) -> Vec<serde_json::Value> {
        self.histories().map(|(name,initial,update)|serde_json::json!({"name":name,"initial":initial,"update":update.to_string()})).collect()
    }
    pub fn assumptions(&self) -> &Ltl {
        &self.assumptions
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
    pub(crate) fn observed_cells<'a>(
        &'a self,
        observed: &'a BTreeSet<&str>,
    ) -> impl Iterator<Item = &'a str> {
        self.histories
            .iter()
            .chain(
                self.folded
                    .iter()
                    .filter(|h| observed.contains(h.name.as_str())),
            )
            .map(|h| h.name.as_str())
    }
}

pub fn check(
    original: &Contract,
    proposal: &Proposal,
    checker: &dyn TemporalChecker,
) -> Result<CheckedReduction, String> {
    // Match by label, never by position, before running any temporal queries.
    let mut by_clock = BTreeMap::new();
    let mut reserved = original.atoms();
    for d in &original.clock_assumptions {
        by_clock.insert(d.clock.as_str(), None);
        reserved.extend(d.assumptions.atoms());
    }
    for d in &proposal.clock_assumptions {
        let slot = by_clock
            .get_mut(d.clock.as_str())
            .ok_or_else(|| format!("unknown clock domain: {}", d.clock))?;
        if slot.replace(d).is_some() {
            return Err(format!("duplicate clock domain: {}", d.clock));
        }
    }
    let domains = original
        .clock_assumptions
        .iter()
        .map(|d| {
            by_clock
                .remove(d.clock.as_str())
                .flatten()
                .map(|p| (d, p))
                .ok_or_else(|| format!("missing clock domain: {}", d.clock))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // Reserve even later domains' submitted names before synthesizing any cells.
    for h in proposal
        .histories
        .iter()
        .chain(proposal.clock_assumptions.iter().flat_map(|d| &d.histories))
    {
        if !reserved.insert(h.name.clone()) {
            return Err(format!("duplicate or invalid history name: {}", h.name));
        }
    }
    let target: Ltl = proposal.target.parse()?;
    let domain = check_domain(
        original.atoms(),
        &original.assumptions,
        &proposal.histories,
        &proposal.assumptions,
        proposal.groups.assumptions.as_deref(),
        &target,
        &mut reserved,
        checker,
    )?;
    // TODO: Support top-level `G a` safety conjuncts natively (`G a & psi`)
    // instead of encoding them via sticky `ok' = ok & a` histories and `FG ok`:
    // discharge target `G a` as 1-step `(Safe)` edge obligations (`sample => a`)
    // in coverage checking, and lower top-level assumption `G c` directly into
    // the admissible step relation.
    let target_plan = reactivity::plan(&target)?;
    groups::check(
        "target",
        &original.target,
        &target,
        &domain.histories,
        proposal.groups.target.as_deref(),
        checker,
    )?;
    let mut clock_assumptions = Vec::new();
    for (d, p) in domains {
        let domain = check_domain(
            d.assumptions.atoms(),
            &d.assumptions,
            &p.histories,
            &p.assumptions,
            p.groups.as_deref(),
            &Ltl::Constant(true),
            &mut reserved,
            checker,
        )
        .map_err(|e| format!("{}: {e}", d.clock))?;
        clock_assumptions.push(CheckedClockAssumption {
            clock: d.clock.clone(),
            domain,
        });
    }
    Ok(CheckedReduction {
        domain,
        original: original.clone(),
        target,
        target_plan,
        clock_assumptions,
    })
}

#[allow(clippy::too_many_arguments)]
fn check_domain(
    atoms: BTreeSet<String>,
    original: &Ltl,
    proposed_histories: &[HistoryProposal],
    proposed: &str,
    groups: Option<&[Group]>,
    target: &Ltl,
    reserved: &mut BTreeSet<String>,
    checker: &dyn TemporalChecker,
) -> Result<CheckedDomain, String> {
    let mut names = atoms.clone();
    let mut histories = Vec::new();
    for h in proposed_histories {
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
    let mut assumptions: Ltl = proposed.parse()?;
    if !target.atoms().is_subset(&names) || !assumptions.atoms().is_subset(&names) {
        return Err("reduction: unknown proposition".into());
    }
    // Group numbers refer to the submitted text, not to synthesized env_ok.
    if let Some(groups) = groups {
        groups::check(
            "assumptions",
            original,
            &assumptions,
            &histories,
            Some(groups),
            checker,
        )?;
    }
    let (folded, compaction) =
        premises::compact(&mut histories, target, &mut assumptions, &atoms, reserved);
    let assumption_plan = reactivity::plan(&assumptions)?;
    if groups.is_none() {
        groups::check(
            "assumptions",
            original,
            &assumptions,
            &histories,
            None,
            checker,
        )?;
    } else if let Some((terms, replacement)) = compaction {
        let mut all = histories.clone();
        all.extend_from_slice(&folded);
        groups::check(
            "assumptions compaction",
            &terms,
            &replacement,
            &all,
            None,
            checker,
        )?;
    }
    Ok(CheckedDomain {
        histories,
        folded,
        atoms,
        assumptions,
        assumption_plan,
    })
}

/// Total deterministic Boolean recurrences have exactly one extension for
/// every original AP trace. All right-hand sides read the same CURRENT state;
/// neither initial conditions nor synchronous updates may be dropped.
/// NOTE: Encode memory of past samples in future LTL to use Spot's
/// infinite-word checker directly. The recurrence defines the history's
/// meaning; equivalence checks its use, not a second past-LTL annotation.
pub(super) fn dependencies(histories: &[History], formula: &Ltl) -> BTreeSet<String> {
    // Omitted cells have a unique total extension and cannot constrain any
    // retained AP or history. Include transitive and mutually recursive reads.
    let mut live = formula.atoms();
    loop {
        let old = live.len();
        for h in histories {
            if live.contains(&h.name) {
                live.extend(h.update.atoms());
            }
        }
        if live.len() == old {
            break;
        }
    }
    live
}

pub(super) fn history_extension(histories: &[History], formula: &Ltl) -> Result<Ltl, String> {
    let live = dependencies(histories, formula);
    let mut seen = BTreeSet::new();
    histories
        .iter()
        .filter(|h| live.contains(&h.name))
        .try_fold(Ltl::Constant(true), |relation, h| {
            if !h.update.is_state() || !seen.insert(&h.name) {
                return Err(format!("invalid live history: {}", h.name));
            }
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
            Ok(Ltl::binary(
                B::And,
                relation,
                Ltl::binary(B::And, initial, update),
            ))
        })
}

fn conjuncts<'a>(f: &'a Ltl, out: &mut Vec<&'a Ltl>) {
    match f {
        Ltl::Binary(B::And, a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        Ltl::Constant(true) => {}
        f => out.push(f),
    }
}

pub(super) fn source_conjuncts(f: &Ltl) -> Vec<&Ltl> {
    let mut out = Vec::new();
    conjuncts(f, &mut out);
    out
}

pub(super) fn evaluate<'a>(
    f: &Ltl,
    formula: &mut Formula,
    lookup: &impl Fn(&str) -> Option<&'a BoolTerm>,
) -> Result<BoolTerm, String> {
    Ok(match f {
        Ltl::Constant(x) => formula.boolean(*x),
        Ltl::Atom(x) => lookup(x)
            .ok_or_else(|| format!("unbound proposition {x}"))?
            .clone(),
        Ltl::Unary(U::Not, x) => {
            let x = evaluate(x, formula, lookup)?;
            formula.not(x)
        }
        Ltl::Binary(op @ (B::And | B::Or), a, b) => {
            let a = evaluate(a, formula, lookup)?;
            let b = evaluate(b, formula, lookup)?;
            if *op == B::And {
                formula.and(a, b)
            } else {
                formula.or(a, b)
            }
        }
        _ => return Err("expected state predicate, found temporal operator".into()),
    })
}
