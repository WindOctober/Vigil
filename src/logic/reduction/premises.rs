//! Fold independent, absorbing safety monitors on the same sampling trace.
use super::*;

/// An `ok` cell accumulates `ok & condition`; a `bad` cell accumulates
/// `bad | violation`. The good literal starts true and can only fall.
pub(super) fn condition(h: &History, good: &Ltl) -> Option<Ltl> {
    let cell = Ltl::Atom(h.name.clone());
    let (op, literal) = if h.initial {
        (B::And, cell.clone())
    } else {
        (B::Or, cell.clone().negated())
    };
    let Ltl::Binary(actual, a, b) = &h.update else {
        return None;
    };
    if good != &literal || *actual != op {
        return None;
    }
    let rhs = if **a == cell {
        b
    } else if **b == cell {
        a
    } else {
        return None;
    };
    Some(match rhs.as_ref() {
        inner if h.initial => inner.clone(),
        Ltl::Unary(U::Not, inner) => *inner.clone(),
        inner => inner.clone().negated(),
    })
}

pub(super) fn compact(
    histories: &mut Vec<History>,
    target: &Ltl,
    assumptions: &mut Ltl,
    atoms: &BTreeSet<String>,
    reserved: &mut BTreeSet<String>,
) -> (Vec<History>, Option<(Ltl, Ltl)>) {
    let mut terms = vec![];
    conjuncts(assumptions, &mut terms);
    if terms.len() < 2 {
        return (vec![], None);
    }
    let by_name: BTreeMap<_, _> = histories.iter().map(|h| (h.name.as_str(), h)).collect();
    let mut shared = target.atoms();
    for h in histories.iter() {
        shared.extend(h.update.atoms().into_iter().filter(|n| n != &h.name));
    }
    let candidate = |term: &Ltl| {
        let Ltl::Unary(outer, inner) = term else {
            return None;
        };
        let Ltl::Unary(inner, pred) = inner.as_ref() else {
            return None;
        };
        if !matches!(
            (outer, inner),
            (U::Always, U::Eventually) | (U::Eventually, U::Always)
        ) {
            return None;
        }
        let atom = match pred.as_ref() {
            Ltl::Unary(U::Not, atom) => atom,
            atom => atom,
        };
        let Ltl::Atom(name) = atom else { return None };
        let guard = condition(by_name.get(name.as_str())?, pred)?;
        guard
            .atoms()
            .is_subset(atoms)
            .then(|| (name.clone(), guard))
    };
    let mut kept = vec![];
    let mut candidates = vec![];
    for term in terms {
        if let Some((name, guard)) = candidate(term) {
            candidates.push((name, guard, term));
        } else {
            shared.extend(term.atoms());
            kept.push(term.clone());
        }
    }
    let mut conditions = BTreeMap::new();
    let mut terms = vec![];
    for (name, guard, term) in candidates {
        if shared.contains(&name) {
            kept.push(term.clone());
        } else {
            conditions.insert(name, guard);
            terms.push(term.clone());
        }
    }
    if conditions.len() < 2 {
        return (vec![], None);
    }
    let name: String = (0..)
        .map(|i| {
            if i == 0 {
                "env_ok".into()
            } else {
                format!("env_ok_{i}")
            }
        })
        .find(|n| reserved.insert(n.clone()))
        .unwrap();
    let cell = Ltl::Atom(name.clone());
    let guard = conjunction(&conditions.values().cloned().collect::<Vec<_>>());
    let (folded, retained) = std::mem::take(histories)
        .into_iter()
        .partition(|h| conditions.contains_key(&h.name));
    *histories = retained;
    histories.push(History {
        name,
        initial: true,
        update: Ltl::binary(B::And, cell.clone(), guard),
    });
    let replacement = Ltl::unary(U::Eventually, Ltl::unary(U::Always, cell));
    kept.insert(0, replacement.clone());
    *assumptions = conjunction(&kept);
    (folded, Some((conjunction(&terms), replacement)))
}

pub(super) fn conjunction(terms: &[Ltl]) -> Ltl {
    match terms {
        [] => Ltl::Constant(true),
        [one] => one.clone(),
        _ => {
            let (a, b) = terms.split_at(terms.len() / 2);
            Ltl::binary(B::And, conjunction(a), conjunction(b))
        }
    }
}
