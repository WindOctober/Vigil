//! Exact CNF planning for Boolean combinations of GF/FG state predicates.
//! Clause negations remain GF/FG formulas on the same run.
use super::ltl::{Binary as B, Ltl, Unary as U};

use serde_json::{Value, json};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::Hash;

pub const MAX_CNF_CLAUSES: usize = 4096;

#[derive(Clone, Debug)]
pub struct Clause {
    pub name: String,
    pub formula: Ltl,
}

impl Clause {
    pub fn negated(&self) -> Result<Ltl, String> {
        nnf(&self.formula, true)
    }
}

pub fn plan(formula: &Ltl) -> Result<Vec<Clause>, String> {
    let mut literals = Literals::default();
    let clauses = cnf(factor(nnf(formula, false)?), &mut literals)?;
    if clauses.is_empty() {
        return Ok(vec![Clause {
            name: "clause-001".into(),
            formula: Ltl::Constant(true),
        }]);
    }
    Ok(clauses
        .into_iter()
        .enumerate()
        .map(|(i, c)| Clause {
            name: format!("clause-{:03}", i + 1),
            formula: join(
                B::Or,
                c.into_iter()
                    .map(|id| literals.values[id].clone())
                    .collect(),
            ),
        })
        .collect())
}

fn nnf(f: &Ltl, negative: bool) -> Result<Ltl, String> {
    Ok(match f {
        Ltl::Constant(x) => Ltl::Constant(*x ^ negative),
        Ltl::Unary(U::Not, x) => nnf(x, !negative)?,
        Ltl::Binary(op @ (B::And | B::Or), a, b) => {
            let op = if negative {
                if *op == B::And { B::Or } else { B::And }
            } else {
                *op
            };
            match (nnf(a, negative)?, nnf(b, negative)?) {
                (Ltl::Constant(v), other) | (other, Ltl::Constant(v)) => {
                    if v == (op == B::And) {
                        other
                    } else {
                        Ltl::Constant(v)
                    }
                }
                (a, b) => Ltl::binary(op, a, b),
            }
        }
        Ltl::Unary(outer @ (U::Always | U::Eventually), inner) => {
            let inner_op = if *outer == U::Always {
                U::Eventually
            } else {
                U::Always
            };
            // TODO: Peel top-level `G a` state predicates before GF/FG planning
            // so safety conjuncts are checked via `(Safe)` rather than `FG ok`.
            let Ltl::Unary(op, predicate) = inner.as_ref() else {
                return Err("reduction requires GF/FG of state predicates".into());
            };
            if *op != inner_op || !predicate.is_state() {
                return Err("reduction requires GF/FG of state predicates".into());
            }
            let (outer, inner) = if negative {
                (inner_op, *outer)
            } else {
                (*outer, inner_op)
            };
            let mut p = predicate.as_ref();
            let mut negate = negative;
            while let Ltl::Unary(U::Not, x) = p {
                negate = !negate;
                p = x;
            }
            if let Ltl::Constant(v) = p {
                return Ok(Ltl::Constant(*v ^ negate));
            }
            let p = if negate {
                p.clone().negated()
            } else {
                p.clone()
            };
            Ltl::unary(outer, Ltl::unary(inner, p))
        }
        _ => {
            return Err("reduction must be a Boolean combination of GF/FG state predicates".into());
        }
    })
}

fn join(op: B, terms: Vec<Ltl>) -> Ltl {
    terms
        .into_iter()
        .reduce(|a, b| Ltl::binary(op, a, b))
        .unwrap_or(Ltl::Constant(op == B::And))
}
fn parts(f: Ltl, op: B) -> Vec<Ltl> {
    fn flatten(f: Ltl, op: B, out: &mut Vec<Ltl>) {
        match f {
            Ltl::Binary(o, a, b) if o == op => {
                flatten(*a, op, out);
                flatten(*b, op, out);
            }
            x => out.push(x),
        }
    }
    let mut v = vec![];
    flatten(f, op, &mut v);
    v
}

// Input order breaks ties, keeping clause names/reports deterministic.
fn shared<'a, T: Eq + Hash>(terms: impl Iterator<Item = &'a T>) -> Option<&'a T> {
    let mut counts = HashMap::new();
    let mut best = None;
    let mut max = 1;
    for t in terms {
        let n = counts.entry(t).or_insert(0);
        *n += 1;
        if *n > max {
            max = *n;
            best = Some(t);
        }
    }
    best
}
fn factor(f: Ltl) -> Ltl {
    match f {
        Ltl::Binary(B::And, a, b) => Ltl::binary(B::And, factor(*a), factor(*b)),
        Ltl::Binary(B::Or, ..) => {
            let groups = parts(f, B::Or)
                .into_iter()
                .map(|d| {
                    let mut items = parts(d, B::And).into_iter().map(factor).collect::<Vec<_>>();
                    let mut seen = HashSet::new();
                    items.retain(|x| seen.insert(x.clone()));
                    items
                })
                .collect();
            factored_or(groups)
        }
        x => x,
    }
}
fn factored_or(mut groups: Vec<Vec<Ltl>>) -> Ltl {
    while let Some(common) = shared(groups.iter().flatten()).cloned() {
        let (affected, mut rest): (Vec<_>, Vec<_>) =
            groups.into_iter().partition(|g| g.contains(&common));
        let mut term = vec![common.clone()];
        if !affected.iter().any(|g| g.len() == 1) {
            let rem = factored_or(
                affected
                    .into_iter()
                    .map(|mut g| {
                        g.retain(|x| x != &common);
                        g
                    })
                    .collect(),
            );
            for x in parts(rem, B::And) {
                insert(&mut term, x);
            }
        }
        rest.push(term);
        groups = rest;
    }
    join(B::Or, groups.into_iter().map(|g| join(B::And, g)).collect())
}

// Compact integer literal sets. Adjacent ids (id ^ 1) denote exact duals.
#[derive(Default)]
struct Literals {
    ids: HashMap<Ltl, usize>,
    values: Vec<Ltl>,
}
impl Literals {
    fn id(&mut self, f: &Ltl) -> Result<usize, String> {
        if let Some(&i) = self.ids.get(f) {
            return Ok(i);
        }
        let id = self.values.len();
        for literal in [f.clone(), nnf(f, true)?] {
            self.ids.insert(literal.clone(), self.values.len());
            self.values.push(literal);
        }
        Ok(id)
    }
}
type Cnf = Vec<Vec<usize>>;
fn bounded(n: usize) -> Result<(), String> {
    if n > MAX_CNF_CLAUSES {
        Err(format!("CNF expansion exceeds {MAX_CNF_CLAUSES} clauses"))
    } else {
        Ok(())
    }
}
fn simplify(mut clauses: Cnf) -> Cnf {
    let mut seen = HashSet::new();
    clauses.retain(|c| seen.insert(c.clone()));
    // Strict subsets must be shorter. Avoid comparing all equal-sized clauses.
    let mut sizes: Vec<_> = clauses.iter().collect();
    sizes.sort_by_key(|c| c.len());
    let keep: Vec<_> = clauses
        .iter()
        .map(|c| {
            !sizes
                .iter()
                .take_while(|s| s.len() < c.len())
                .any(|s| s.iter().all(|v| c.binary_search(v).is_ok()))
        })
        .collect();
    clauses
        .into_iter()
        .zip(keep)
        .filter_map(|(c, k)| k.then_some(c))
        .collect()
}
fn cnf(f: Ltl, lits: &mut Literals) -> Result<Cnf, String> {
    Ok(match f {
        Ltl::Constant(true) => vec![],
        Ltl::Constant(false) => vec![vec![]],
        Ltl::Binary(B::And, ..) => {
            let mut clauses = vec![];
            for term in parts(f, B::And) {
                let more = cnf(term, lits)?;
                bounded(clauses.len() + more.len())?;
                clauses.extend(more);
            }
            simplify(clauses)
        }
        Ltl::Binary(B::Or, a, b) => {
            let a = cnf(*a, lits)?;
            if a.is_empty() {
                return Ok(a);
            }
            let b = cnf(*b, lits)?;
            bounded(a.len().saturating_mul(b.len()))?;
            let mut result = vec![];
            for x in &a {
                for y in &b {
                    let mut c = x.clone();
                    c.extend(y);
                    c.sort_unstable();
                    c.dedup();
                    if !c.windows(2).any(|w| w[0] ^ 1 == w[1]) {
                        result.push(c);
                    }
                }
            }
            simplify(result)
        }
        x => vec![vec![lits.id(&x)?]],
    })
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct StreettBranch {
    pub fg: Vec<Ltl>,
    pub gf: Vec<Ltl>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreettConstraint {
    pub name: String,
    pub branches: Vec<StreettBranch>,
}
#[derive(Clone, Debug)]
pub struct JointObligation {
    pub name: String,
    pub target: Clause,
    pub suffix: Vec<Ltl>,
    pub justice: Vec<Ltl>,
    pub streett: Vec<StreettConstraint>,
    pub vacuous: bool,
}
fn insert<T: Eq>(dst: &mut Vec<T>, x: T) {
    if !dst.contains(&x) {
        dst.push(x);
    }
}
impl StreettBranch {
    fn literal(f: Ltl) -> Self {
        let Ltl::Unary(op, x) = f else {
            unreachable!("planned GF/FG")
        };
        let Ltl::Unary(_, p) = *x else {
            unreachable!("planned predicate")
        };
        let mut b = Self::default();
        if op == U::Always {
            b.gf.push(*p)
        } else {
            b.fg.push(*p)
        }
        b
    }
    fn merge(&mut self, other: Self) {
        for p in other.gf {
            insert(&mut self.gf, p);
        }
        for p in other.fg {
            insert(&mut self.fg, p);
        }
    }
}
fn group_branches(mut constraints: Vec<StreettConstraint>) -> Vec<StreettConstraint> {
    while let Some(common) = shared(
        constraints
            .iter()
            .filter(|s| s.branches.len() == 2)
            .flat_map(|s| &s.branches),
    )
    .cloned()
    {
        let mut merged = StreettBranch::default();
        let mut name = None;
        constraints.retain(|s| {
            if s.branches.len() == 2
                && let Some(i) = s.branches.iter().position(|b| b == &common)
            {
                name.get_or_insert_with(|| s.name.clone());
                merged.merge(s.branches[1 - i].clone());
                false
            } else {
                true
            }
        });
        let mut branches = vec![common];
        insert(&mut branches, merged);
        constraints.push(StreettConstraint {
            name: name.unwrap(),
            branches,
        });
    }
    constraints
}
pub fn plan_assumptions(
    assumptions: &Ltl,
) -> Result<(StreettBranch, Vec<StreettConstraint>, bool), String> {
    let mut units = StreettBranch::default();
    let mut streett = vec![];
    let mut vacuous = false;
    for c in plan(assumptions)? {
        match c.formula {
            Ltl::Constant(v) => vacuous |= !v,
            f => {
                let mut branches: Vec<_> = parts(f, B::Or)
                    .into_iter()
                    .map(StreettBranch::literal)
                    .collect();
                if branches.len() == 1 {
                    units.merge(branches.pop().unwrap());
                } else {
                    streett.push(StreettConstraint {
                        name: c.name,
                        branches,
                    });
                }
            }
        }
    }
    let mut streett = group_branches(streett);
    streett.retain(|s| {
        if s.branches.len() == 1 {
            units.merge(s.branches[0].clone());
            false
        } else {
            true
        }
    });
    Ok((units, streett, vacuous))
}
pub fn plan_joint(assumptions: &Ltl, target: &Ltl) -> Result<Vec<JointObligation>, String> {
    let targets = plan(target)?;
    let (units, streett, vacuous) = plan_assumptions(assumptions)?;
    targets
        .into_iter()
        .map(|target| {
            let mut units = units.clone();
            let mut vacuous = vacuous;
            for f in parts(target.negated()?, B::And) {
                match f {
                    Ltl::Constant(v) => vacuous |= !v,
                    f => units.merge(StreettBranch::literal(f)),
                }
            }
            Ok(JointObligation {
                name: target.name.clone(),
                target,
                suffix: units.fg,
                justice: units.gf,
                streett: streett.clone(),
                vacuous,
            })
        })
        .collect()
}
impl JointObligation {
    pub fn atoms(&self) -> BTreeSet<String> {
        let branches = self.streett.iter().flat_map(|s| &s.branches);
        self.target
            .formula
            .atoms()
            .into_iter()
            .chain(
                self.suffix
                    .iter()
                    .chain(&self.justice)
                    .chain(branches.flat_map(|b| b.fg.iter().chain(&b.gf)))
                    .flat_map(Ltl::atoms),
            )
            .collect()
    }
    // Without alternative branches, negating acceptance gives the familiar
    // single disjunctive proof clause. Otherwise keep the alternatives explicit.
    pub fn describe(&self) -> Value {
        let mut v = describe_acceptance(&self.suffix, &self.justice, &self.streett, self.vacuous);
        v["name"] = json!(self.name);
        v["target"] = json!(self.target.formula.to_string());
        if self.streett.is_empty() {
            let mut disjuncts = vec![];
            for (op, inner, ps) in [
                (U::Always, U::Eventually, &self.suffix),
                (U::Eventually, U::Always, &self.justice),
            ] {
                for p in ps {
                    let not = match p {
                        Ltl::Unary(U::Not, x) => *x.clone(),
                        p => p.clone().negated(),
                    };
                    disjuncts.push(Ltl::unary(op, Ltl::unary(inner, not)));
                }
            }
            v["formula"] = if self.vacuous {
                "True".into()
            } else {
                join(B::Or, disjuncts).to_string().into()
            };
        }
        v
    }
}

pub(super) fn describe_acceptance(
    suffix: &[Ltl],
    justice: &[Ltl],
    constraints: &[StreettConstraint],
    vacuous: bool,
) -> Value {
    let strings = |xs: &[Ltl]| xs.iter().map(ToString::to_string).collect::<Vec<_>>();
    let streett: Vec<_> = constraints
        .iter()
        .map(|s| {
            let branches: Vec<_> = s
                .branches
                .iter()
                .map(|b| json!({"fg":strings(&b.fg),"gf":strings(&b.gf)}))
                .collect();
            json!({"name":s.name,"branches":branches})
        })
        .collect();
    json!({
            "unit_suffix":strings(suffix),"unit_justice":strings(justice),
            "vacuous":vacuous,"streett_assumptions":streett})
}
