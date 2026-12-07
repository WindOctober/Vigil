//! Linear SEREs over sampled letters. A launch reads offset zero even when
//! interrupted. Only transitions to a *later* letter observe the interrupt.
use super::*;
use crate::logic::sequence::{Binding, Run, Sequence};

fn and(a: &str, b: &str) -> String {
    match (a, b) {
        ("FALSE", _) | (_, "FALSE") => "FALSE".into(),
        ("TRUE", x) | (x, "TRUE") => x.into(),
        _ => format!("({a} & {b})"),
    }
}
fn or(a: &str, b: &str) -> String {
    match (a, b) {
        ("TRUE", _) | (_, "TRUE") => "TRUE".into(),
        ("FALSE", x) | (x, "FALSE") => x.into(),
        _ => format!("({a} | {b})"),
    }
}
fn not(a: &str) -> String {
    match a {
        "FALSE" => "TRUE".into(),
        "TRUE" => "FALSE".into(),
        _ => format!("(! {a})"),
    }
}
fn next(a: &str) -> String {
    match a {
        "FALSE" | "TRUE" => a.into(),
        _ => format!("(X {a})"),
    }
}

fn validate(s: &Sequence) -> Result<(), String> {
    if s.runs.iter().all(|r| r.min == 0)
        || s.runs
            .iter()
            .any(|r| !r.test.is_state() || r.max.is_some_and(|n| n < r.min))
        || s.interrupt.as_ref().is_some_and(|c| !c.is_state())
    {
        return Err("expected a non-nullable sequence of sampled Boolean tests".into());
    }
    Ok(())
}

/// Weak closure permits waiting forever only if the residual finite-word
/// language is nonempty. Exported tests are positive APs/conjunctions, but
/// simultaneous AP substitution can also produce contradictory letters.
fn possible(test: &Ltl, deadline: Option<Instant>) -> Result<bool, BuildError> {
    fn eval(f: &Ltl, values: &BTreeMap<&str, bool>) -> Option<bool> {
        match f {
            Ltl::Constant(b) => Some(*b),
            Ltl::Atom(a) => values.get(a.as_str()).copied(),
            Ltl::Unary(U::Not, x) => eval(x, values).map(|p| !p),
            Ltl::Binary(op, a, b) => {
                let stop = *op == B::Or;
                match (eval(a, values), eval(b, values)) {
                    (Some(x), _) if x == stop => Some(stop),
                    (_, Some(x)) if x == stop => Some(stop),
                    (Some(_), Some(_)) => Some(!stop),
                    _ => None,
                }
            }
            _ => unreachable!("validated state predicate"),
        }
    }
    fn sat<'a>(
        f: &Ltl,
        atoms: &[&'a str],
        values: &mut BTreeMap<&'a str, bool>,
        deadline: Option<Instant>,
        steps: &mut u32,
    ) -> Result<bool, BuildError> {
        *steps = steps.wrapping_add(1);
        if *steps & 0x3ff == 0 && deadline.is_some_and(|d| Instant::now() >= d) {
            return Err(BuildError::Timeout);
        }
        if let Some(b) = eval(f, values) {
            return Ok(b);
        }
        let (a, rest) = atoms.split_first().unwrap();
        for b in [true, false] {
            values.insert(a, b);
            if sat(f, rest, values, deadline, steps)? {
                return Ok(true);
            }
        }
        values.remove(a);
        Ok(false)
    }
    let atoms = test.atoms();
    sat(
        test,
        &atoms.iter().map(String::as_str).collect::<Vec<_>>(),
        &mut BTreeMap::new(),
        deadline,
        &mut 0,
    )
}

impl Model {
    /// Recognize a single sequence among state disjuncts of a G, independent
    /// of parenthesization. Only use these initialized monitors
    /// at time zero, not for obligations restarted under X, U, G, etc.
    pub(super) fn monitor(&mut self, body: &Ltl) -> Result<Option<String>, BuildError> {
        fn split<'a>(
            x: &'a Ltl,
            seq: &mut Option<&'a Sequence>,
            guards: &mut Vec<&'a Ltl>,
        ) -> bool {
            match x {
                Ltl::Binary(B::Or, a, b) => split(a, seq, guards) && split(b, seq, guards),
                Ltl::Sequence(s) => seq.replace(s).is_none(),
                x if x.is_state() => {
                    guards.push(x);
                    true
                }
                _ => false,
            }
        }
        let (mut seq, mut guards) = (None, Vec::new());
        if !split(body, &mut seq, &mut guards) {
            return Ok(None);
        }
        let Some(s) = seq else { return Ok(None) };
        validate(s)?;
        let mut guard = "FALSE".to_string();
        for g in guards {
            guard = or(&guard, &self.expr(g)?);
        }
        let launch = not(&guard);
        let c = self.interrupt(s)?;
        let enabled = not(&c);
        if let Binding::Suffix(tail) = &s.binding {
            let matched = self.endpoints(&s.runs, &launch, &enabled)?;
            return Ok(Some(format!("(G ({matched} -> {}))", self.expr(tail)?)));
        }
        if s.runs.iter().all(|r| r.max == Some(r.min)) {
            let mut active = launch;
            let mut violation = "FALSE".to_string();
            for (j, t) in s
                .runs
                .iter()
                .flat_map(|r| std::iter::repeat_n(&r.test, r.min as usize))
                .enumerate()
            {
                if j != 0 {
                    active = and(&self.delay(&active), &enabled);
                }
                violation = or(&violation, &and(&active, &not(&self.expr(t)?)));
            }
            return Ok(Some(format!("(G {})", not(&violation))));
        }
        if s.binding == Binding::Strong
            && let [wait, response] = s.runs.as_slice()
            && wait.test == Ltl::Constant(true)
            && wait.max.is_none()
            && wait.min >= 1
            && response.min == 1
            && response.max == Some(1)
        {
            let k = wait.min;
            let w = (u32::BITS - k.leading_zeros()).max(2);
            let word = |v| format!("0ud{w}_{v}");
            let (cnt, pend) = (self.fresh(), self.fresh());
            self.cell(
                &cnt,
                &format!("unsigned word[{w}]"),
                &word(k),
                &format!(
                    "case {launch} : {}; {cnt} < {} : {cnt} + {}; TRUE : {}; esac",
                    word(0),
                    word(k),
                    word(1),
                    word(k)
                ),
            );
            let resp = self.expr(&response.test)?;
            let clear = and(&resp, &format!("({cnt} >= {})", word(k - 1)));
            self.cell(
                &pend,
                "boolean",
                "FALSE",
                &or(&launch, &and(&and(&pend, &enabled), &not(&clear))),
            );
            // Infinitely many responses/cancels discharge every launch. After
            // the last such event, the latest pending launch must have cleared.
            return Ok(Some(format!(
                "((G (F {})) | (G (F (! {pend}))))",
                or(&resp, &c)
            )));
        }
        Ok(None)
    }
    fn interrupt(&mut self, s: &Sequence) -> Result<String, BuildError> {
        s.interrupt
            .as_ref()
            .map_or_else(|| Ok("FALSE".into()), |c| self.expr(c))
    }
    /// Forward subset construction. `ends` denotes all nonempty prefix
    /// endpoints at this sample. Nullable prefixes also admit a fresh launch.
    fn endpoints(
        &mut self,
        runs: &[Run],
        launch: &str,
        enabled: &str,
    ) -> Result<String, BuildError> {
        let mut ends = "FALSE".to_string();
        let mut nullable = true;
        for r in runs {
            if r.max == Some(0) {
                continue;
            }
            let test = self.expr(&r.test)?;
            let mut entry = if ends == "FALSE" {
                ends.clone()
            } else {
                and(&self.delay(&ends), enabled)
            };
            if nullable {
                entry = or(&entry, launch);
            }
            if r.min != 0 {
                ends = "FALSE".into();
                nullable = false;
            }
            let limit = r.max.unwrap_or(r.min.max(1));
            for j in 1..=limit {
                let mut hit = and(&entry, &test);
                if j == limit && r.max.is_none() {
                    let loopback = self.fresh();
                    hit = or(&hit, &and(&and(&loopback, enabled), &test));
                    self.cell(&loopback, "boolean", "FALSE", &hit);
                }
                if j >= r.min {
                    ends = or(&ends, &hit);
                }
                if j < limit {
                    entry = and(&self.delay(&hit), enabled);
                }
            }
        }
        Ok(ends)
    }

    /// Backward counterpart of `endpoints`. `rest` matches a NONEMPTY word
    /// starting here; `nullable` separately allows the previous letter to be
    /// the endpoint. Thus |-> tests its tail here, not one X too late.
    pub(super) fn sequence_to_ltl(&mut self, s: &Sequence) -> Result<String, BuildError> {
        validate(s)?;
        const MAX_EXPANSION_BYTES: usize = 4_000_000;
        let suffix = matches!(s.binding, Binding::Suffix(_));
        let end = if let Binding::Suffix(t) = &s.binding {
            not(&self.expr(t)?)
        } else {
            "TRUE".into()
        };
        let c = self.interrupt(s)?;
        let guard = |f: &str| if suffix { and(&not(&c), f) } else { or(&c, f) };
        let mut weak = s.binding == Binding::Weak && s.runs.iter().any(|r| r.max.is_none());
        if weak {
            for r in &s.runs {
                if r.min > 0 && !possible(&r.test, self.deadline)? {
                    weak = false;
                    break;
                }
            }
        }
        let mut rest = "FALSE".to_string();
        let mut nullable = true;
        let mut has_letter = false;
        for r in s.runs.iter().rev() {
            if r.max == Some(0) {
                continue;
            }
            let t = self.expr(&r.test)?;
            let skip = rest.clone();
            let consume = |rest: &str, nullable: bool, more: bool| {
                let later = if more {
                    next(&guard(rest))
                } else {
                    "FALSE".into()
                };
                and(&t, &or(if nullable { &end } else { "FALSE" }, &later))
            };
            match r.max {
                Some(n) => {
                    for _ in r.min..n {
                        if skip.len() + rest.len() + t.len() > MAX_EXPANSION_BYTES {
                            return Err("sequence LTL expansion too large".to_string().into());
                        }
                        rest = or(&skip, &consume(&rest, nullable, has_letter));
                        has_letter = true;
                    }
                }
                None => {
                    // D = stop | (t & X guard(D)); use the least fixed point
                    // for strong matches/counterexamples, greatest for weak.
                    let stop = if nullable {
                        or(&skip, &and(&t, &end))
                    } else {
                        skip
                    };
                    let step = if suffix { and(&not(&c), &t) } else { t.clone() };
                    let done = guard(&stop);
                    let mut later = format!("({step} U {done})");
                    if weak {
                        later = or(&later, &format!("(G {step})"));
                    }
                    rest = or(&stop, &and(&t, &next(&later)));
                    has_letter = true;
                }
            }
            // Several variable-length or repeated runs can multiply the pure-LTL
            // text size. Refuse the query rather than dropping alternatives on overflow.
            if rest.len() > MAX_EXPANSION_BYTES {
                return Err("sequence LTL expansion too large".to_string().into());
            }
            for _ in 0..r.min {
                if rest.len() + t.len() > MAX_EXPANSION_BYTES {
                    return Err("sequence LTL expansion too large".to_string().into());
                }
                rest = consume(&rest, nullable, has_letter);
                nullable = false;
                has_letter = true;
            }
            if rest.len() > MAX_EXPANSION_BYTES {
                return Err("sequence LTL expansion too large".to_string().into());
            }
        }
        Ok(if suffix { not(&rest) } else { rest })
    }
}
