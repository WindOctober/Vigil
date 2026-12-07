//! Bounded diagnostics on a projection, never proof premises. A predecessor
//! need not itself be reachable. Its absence only suffices if startup is also
//! incompatible with the *same* cube.
use super::{
    Frame,
    probes::{self, Field},
};
use crate::{
    abstraction::Graph,
    solver::{Portfolio, Query, Status},
    symbolic::{
        formula::{BoolTerm, Formula, Sort},
        logic::Logic,
        transition::TransitionSystem,
    },
};
use serde_json::{Value, json};
use std::{
    cmp::Reverse,
    collections::BTreeMap,
    time::{Duration, Instant},
};

pub(super) struct Context<'a> {
    pub solver: &'a Portfolio,
    pub initial: BoolTerm,
    pub step: BoolTerm,
}

pub(super) struct Assignment<'a> {
    pub name: String,
    pub pre: &'a Logic,
    pub post: &'a Logic,
    pub bits: String,
}

fn logic_from_digits(f: &mut Formula, bits: &str, signed: bool) -> Option<Logic> {
    if bits.is_empty() || bits.len() > 64 {
        return None;
    }
    let mut payload = String::new();
    let mut special = String::new();
    for digit in bits.bytes() {
        let (p, s) = match digit {
            b'0' => ('0', '0'),
            b'1' => ('1', '0'),
            b'x' => ('0', '1'),
            b'z' => ('1', '1'),
            _ => return None,
        };
        payload.push(p);
        special.push(s);
    }
    Some(Logic {
        payload: f.binary_literal(payload),
        special: f.binary_literal(special),
        width: bits.len() as u32,
        signed,
    })
}

impl<'a> Context<'a> {
    /// Call only after replay: `certified` is the exported facts, or JUST the
    /// earlier dependencies when explaining a failed preservation obligation.
    pub fn global(
        solver: &'a Portfolio,
        sys: &mut TransitionSystem,
        graph: &Graph,
        initial: &BoolTerm,
        domain: &BoolTerm,
        environment: &BoolTerm,
        certified: &[usize],
    ) -> Self {
        let f = &mut sys.formula;
        let mut initial = f.and(initial.clone(), domain.clone());
        let mut step = f.and(environment.clone(), sys.relation.clone());
        for id in graph
            .contract()
            .assumptions
            .iter()
            .map(|a| a.expression)
            .chain(certified.iter().map(|&i| graph.lemmas[i].predicate))
        {
            let pre = f.is_true(sys.pre_expressions[&id].clone());
            let post = f.is_true(sys.post_expressions[&id].clone());
            initial = f.and(initial, pre.clone());
            step = f.and(step, pre);
            step = f.and(step, post);
        }
        Self {
            solver,
            initial,
            step,
        }
    }

    fn check_unsat(&self, assertions: Vec<BoolTerm>, deadline: Instant, cap: u64) -> Option<bool> {
        let until = deadline.min(Instant::now() + Duration::from_millis(cap));
        let remaining = || until.saturating_duration_since(Instant::now());
        if remaining().is_zero() {
            return None;
        }
        // short() bounds the native solve, not query slicing, serialization,
        // inspection, or worker teardown. Bound the caller's wait for all of it.
        let solver = self.solver.short(remaining());
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::Builder::new()
            .spawn(move || {
                let query = Query::new(&assertions, &[]).ok()?;
                let left = until.checked_duration_since(Instant::now())?;
                let status = solver.short(left).check(&query).ok()?.status;
                tx.send(status).ok()
            })
            .ok()?;
        match rx.recv_timeout(remaining()).ok()? {
            Status::Unsat => Some(true),
            Status::Sat => Some(false),
            _ => None,
        }
    }

    fn annotate(&self, f: &mut Formula, assignments: &[Assignment], result: &mut Value) {
        if assignments.is_empty() {
            return;
        }
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut pre = vec![];
        let mut post = vec![];
        for a in assignments {
            if a.bits.len() != a.pre.width() as usize || a.pre.width() != a.post.width() {
                return;
            }
            let Some(v) = logic_from_digits(f, &a.bits, a.pre.signed()) else {
                return;
            };
            pre.push(f.same_value(a.pre.clone(), v.clone()));
            post.push(f.same_value(a.post.clone(), v));
        }
        classify(assignments, result, deadline, |frame, indices, cap| {
            let (base, eqs) = match frame {
                Frame::Before => (&self.initial, &pre),
                Frame::After => (&self.step, &post),
            };
            let assertions = std::iter::once(base.clone())
                .chain(indices.iter().map(|&i| eqs[i].clone()))
                .collect();
            self.check_unsat(assertions, deadline, cap)
        });
    }

    fn annotate_known_at_initial(
        &self,
        f: &mut Formula,
        candidates: &[(&str, &Logic)],
        result: &mut Value,
    ) {
        let deadline = Instant::now() + Duration::from_millis(500);
        let mut known = vec![];
        for &(name, pre) in candidates {
            let k = f.is_known(pre.clone());
            let unknown = f.not(k);
            match self.check_unsat(vec![self.initial.clone(), unknown], deadline, 200) {
                Some(true) => known.push(name),
                Some(false) => (),
                None => break,
            }
        }
        if !known.is_empty() {
            result["known_at_initial"] = json!(known);
        }
    }

    /// Bind exactly the published RTL fields, not rank names or proof aliases.
    pub fn explain<'b>(
        &self,
        f: &mut Formula,
        fields: impl IntoIterator<Item = Field<'b>>,
        result: &mut Value,
    ) {
        let Some(values) = result["rtl_signals"].as_object() else {
            return;
        };
        let mut assignments = vec![];
        let mut candidates = vec![];
        for (name, pre, post) in fields {
            let Some(value) = values.get(name) else {
                continue;
            };
            if !matches!(pre.payload().sort(), Sort::Bits(1..=64))
                || pre.payload().sort() != post.payload().sort()
            {
                continue;
            }
            let Some(bits) = value.as_str().or_else(|| value[0].as_str()) else {
                continue;
            };
            if probes::unknown(bits) || value[1].as_str().is_some_and(probes::unknown) {
                candidates.push((name, pre));
            }
            assignments.push(Assignment {
                name: name.into(),
                pre,
                post,
                bits: bits.into(),
            });
        }
        if assignments.len() == values.len() {
            self.annotate(f, &assignments, result);
        }
        if !candidates.is_empty()
            && result["unknown_signals"]
                .as_array()
                .is_some_and(|xs| !xs.is_empty())
        {
            self.annotate_known_at_initial(f, &candidates, result);
        }
    }
}

/// `check` returns whether the selected projection is disjoint from the
/// initial states (Before) or the global transition image (After).
fn classify(
    assignments: &[Assignment],
    result: &mut Value,
    deadline: Instant,
    mut check: impl FnMut(Frame, &[usize], u64) -> Option<bool>,
) {
    let mut kept: Vec<_> = (0..assignments.len()).collect();
    // SAT here means only that the projection matches an initial state.
    if check(Frame::Before, &kept, 500) != Some(true) {
        return;
    }
    match check(Frame::After, &kept, 800) {
        Some(false) => {
            result["reachability"] = "has_1step_predecessor".into();
            return;
        }
        Some(true) => result["reachability"] = "unreachable_1step".into(),
        None => return,
    }
    let mut order = kept.clone();
    order.sort_by_key(|&i| {
        (
            probes::unknown(&assignments[i].bits),
            Reverse(assignments[i].bits.len()),
        )
    });
    for idx in order {
        if Instant::now() >= deadline || kept.len() == 1 {
            break;
        }
        let trial: Vec<_> = kept.iter().copied().filter(|&i| i != idx).collect();
        match check(Frame::Before, &trial, 250) {
            Some(false) => continue,
            None => break,
            Some(true) => (),
        }
        match check(Frame::After, &trial, 250) {
            Some(true) => kept = trial,
            Some(false) => (),
            None => break,
        }
    }
    // Never truncate a proven cube: a subset may admit a predecessor.
    if kept.len() <= 4 {
        result["unreachable_cube"] = json!(
            kept.iter()
                .map(|&i| (&assignments[i].name, &assignments[i].bits))
                .collect::<BTreeMap<_, _>>()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_literals_round_trip_both_rails() {
        let f = &mut Formula::default();
        let v = logic_from_digits(f, "01xz", true).unwrap();
        assert_eq!(v.payload(), f.binary_literal("0101".into()));
        assert_eq!(v.special(), f.binary_literal("0011".into()));
        assert!(v.signed());
        for invalid in ["", "?", "X", "10z_"] {
            assert!(logic_from_digits(f, invalid, false).is_none());
        }
    }

    #[test]
    fn greedy_cube_is_disjoint_from_both_startup_and_the_global_image() {
        // Independent finite-state oracle: on each step both registers load
        // the same free bit. Unrelated registers and their images are free.
        let f = &mut Formula::default();
        let bit = f.logic_known(1, 0, false);
        let assignments: Vec<_> = (0..8)
            .map(|i| Assignment {
                name: match i {
                    0 => "a".into(),
                    1 => "b".into(),
                    _ => format!("d{}", i - 2),
                },
                pre: &bit,
                post: &bit,
                bits: if i == 0 { "1" } else { "0" }.into(),
            })
            .collect();
        // A timeout before both proofs gives no diagnosis. A timeout while
        // shrinking never licenses reporting four arbitrary literals of eight.
        for (prefix, expected) in [
            (0, json!({})),
            (1, json!({})),
            (2, json!({"reachability":"unreachable_1step"})),
        ] {
            let mut r = json!({});
            let mut answers = std::iter::repeat_n(true, prefix);
            classify(
                &assignments,
                &mut r,
                Instant::now() + Duration::from_secs(2),
                |_, _, _| answers.next(),
            );
            assert_eq!(r, expected);
        }
        let classify_states = |initial, image: &[u8]| {
            let mut r = json!({});
            classify(
                &assignments,
                &mut r,
                Instant::now() + Duration::from_secs(2),
                |frame, kept, _| {
                    let mask = kept.iter().fold(0u8, |mask, &i| mask | (1 << i));
                    Some(!(0..=u8::MAX).any(|s| {
                        let allowed = match frame {
                            Frame::Before => (s & 3) == initial,
                            Frame::After => image.contains(&(s & 3)),
                        };
                        allowed && (s & mask) == (1 & mask)
                    }))
                },
            );
            r
        };
        assert_eq!(
            classify_states(0, &[0, 3]),
            json!({"reachability":"unreachable_1step","unreachable_cube":{"a":"1","b":"0"}})
        );
        // Neither projected literal alone suffices: a=1 matches the image,
        // b=0 matches startup. A minimizer checking only one side is unsound.
        assert_eq!(
            classify_states(0, &[3])["unreachable_cube"],
            json!({"a":"1","b":"0"})
        );
        assert_eq!(classify_states(1, &[0, 3]), json!({}));
        assert_eq!(
            classify_states(0, &[1]),
            json!({"reachability":"has_1step_predecessor"})
        );
    }
}
