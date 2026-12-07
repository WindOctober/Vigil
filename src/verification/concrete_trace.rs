//! Inline stimulus only. Parse runs rather than materializing repeated steps.
use crate::symbolic::eval::BitVal;
use num_bigint::BigInt;
use std::collections::BTreeMap;
pub(crate) const LIMIT: usize = 8192;
pub(super) type Assignments = BTreeMap<String, String>;
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Run {
    pub repeat: usize,
    pub clocks: Vec<String>,
    pub sets: Assignments,
}
#[derive(Clone, Default, Debug, Eq, PartialEq)]
pub(crate) struct Trace {
    pub init: Assignments,
    pub(super) runs: Vec<Run>,
    pub len: usize,
}
fn assignments(s: &str) -> Result<Assignments, String> {
    let mut sets = Assignments::new();
    for a in s.split(',') {
        let (k, v) = a
            .split_once('=')
            .ok_or_else(|| format!("expected target=literal: {a}"))?;
        let (k, v) = (k.trim(), v.trim());
        if k.is_empty() || v.is_empty() || sets.insert(k.into(), v.into()).is_some() {
            return Err(format!("empty or duplicate assignment: {a}"));
        }
    }
    Ok(sets)
}
impl Trace {
    pub fn parse(s: &str) -> Result<Self, String> {
        let mut out = Self::default();
        for mut s in s
            .lines()
            .flat_map(|l| {
                l.split("//")
                    .next()
                    .unwrap()
                    .split('#')
                    .next()
                    .unwrap()
                    .split(';')
            })
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            if let Some(init) = s.strip_prefix("init:") {
                if out.len != 0 || !out.init.is_empty() {
                    return Err("init: must be first".into());
                }
                out.init = assignments(init)?;
                continue;
            }
            let repeat = if let Some((n, rest)) = s.split_once('*') {
                s = rest.trim();
                n.trim()
                    .parse::<usize>()
                    .map_err(|_| "invalid repeat count")?
            } else {
                1
            };
            if repeat == 0 || repeat > LIMIT - out.len {
                return Err("repeat must be positive; at most 8192 steps".into());
            }
            out.len += repeat;
            let mut clocks = vec![];
            if let Some(rest) = s.strip_prefix('@') {
                s = rest;
                loop {
                    let end = s
                        .find(|c: char| c == ',' || c.is_whitespace())
                        .unwrap_or(s.len());
                    let name = &s[..end];
                    if name.is_empty() || name.contains('=') || clocks.iter().any(|n| n == name) {
                        return Err(format!("invalid clock list: @{rest}"));
                    }
                    clocks.push(name.to_owned());
                    s = s[end..].trim_start();
                    if let Some(tail) = s.strip_prefix(',') {
                        s = tail.trim_start();
                    } else {
                        break;
                    }
                }
            }
            out.runs.push(Run {
                repeat,
                clocks,
                sets: if s.is_empty() {
                    Assignments::new()
                } else {
                    assignments(s)?
                },
            });
        }
        Ok(out)
    }
}
/// Decode payload and special separately (X=01, Z=11). Reject truncation.
pub(super) fn literal(s: &str, width: u32) -> Result<[BitVal; 2], String> {
    let text = s.replace('_', "").to_ascii_lowercase();
    let error = || format!("invalid or overflowing {width}-bit literal: {s}");
    let mask = |w: u32| (BigInt::from(1) << w) - 1;
    if let Some(c) = text.strip_prefix('\'')
        && matches!(c, "0" | "1" | "x" | "z")
    {
        return Ok([
            BitVal::new(
                width,
                if matches!(c, "1" | "z") {
                    mask(width)
                } else {
                    0.into()
                },
            ),
            BitVal::new(
                width,
                if matches!(c, "x" | "z") {
                    mask(width)
                } else {
                    0.into()
                },
            ),
        ]);
    }
    let (size, radix, digits) = if let Some((w, rest)) = text.split_once('\'') {
        let w = if w.is_empty() {
            width
        } else {
            w.parse::<u32>().map_err(|_| error())?
        };
        let (r, d) = rest.split_at_checked(1).ok_or_else(error)?;
        (
            w,
            match r {
                "h" => 16,
                "b" => 2,
                "d" => 10,
                "o" => 8,
                _ => return Err(error()),
            },
            d,
        )
    } else if let Some(s) = text.strip_prefix("0x") {
        (width, 16, s)
    } else if let Some(s) = text.strip_prefix("0b") {
        (width, 2, s)
    } else {
        (width, 10, text.as_str())
    };
    if digits.is_empty() || size == 0 {
        return Err(error());
    }
    let (mut p, mut x) = (BigInt::from(0), BigInt::from(0));
    let mut used = 0usize;
    if radix == 10 {
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(error());
        }
        p = BigInt::parse_bytes(digits.as_bytes(), 10).ok_or_else(error)?;
    } else {
        let chunk = match radix {
            16 => 4,
            8 => 3,
            _ => 1,
        };
        for c in digits.chars() {
            let (v, m) = match c {
                'x' => (0, radix - 1),
                'z' => (radix - 1, radix - 1),
                _ => (c.to_digit(radix).ok_or_else(error)?, 0),
            };
            p = (p << chunk) + v;
            x = (x << chunk) + m;
            used += chunk;
        }
        if used < size as usize && digits.starts_with(['x', 'z']) {
            if size > width {
                return Err(error());
            }
            let pad = mask(size) ^ mask(used as u32);
            x |= &pad;
            if digits.starts_with('z') {
                p |= pad;
            }
        }
    }
    if p.bits().max(x.bits()) > u64::from(width.min(size)) {
        return Err(error());
    }
    Ok([BitVal::new(width, p), BitVal::new(width, x)])
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn directives_and_comments() {
        let t = Trace::parse(
            ";init: a=0, @clk=1; // ignore; 4096*\n 2*@clk, b data=42; #ignore\n 4*; @c",
        )
        .unwrap();
        assert_eq!(t.init["@clk"], "1");
        assert_eq!(t.len, 7);
        assert_eq!(t.runs[0].repeat, 2);
        assert_eq!(t.runs[0].clocks, ["clk", "b"]);
        assert_eq!(t.runs[0].sets["data"], "42");
        assert!(t.runs[1].sets.is_empty() && t.runs[1].clocks.is_empty());
        for s in [
            "init:",
            "2*;init: a=1",
            "init:a=0;init:b=0",
            "8192*;1*",
            "0*",
            "999999999999999999999999*",
            "x=1,x=0",
            "@clk,",
            "@",
            "@c,c",
            "-2*",
            "@a x",
            "@c=1",
        ] {
            assert!(Trace::parse(s).is_err(), "{s}");
        }
    }
    #[test]
    fn sized_and_four_state() {
        for (s, w, p, x) in [
            ("42", 8, 42, 0),
            ("0xf_F", 8, 255, 0),
            ("0b11", 2, 3, 0),
            ("4'b1010", 4, 10, 0),
            ("8'hff", 32, 255, 0),
            ("4'hx", 4, 0, 15),
            ("2'b0x", 2, 0, 1),
            ("8'bz", 8, 255, 255),
            ("'x", 8, 0, 255),
            ("'z", 8, 255, 255),
            ("'0", 8, 0, 0),
            ("'1", 8, 255, 0),
        ] {
            assert_eq!(
                literal(s, w).unwrap(),
                [BitVal::new(w, p), BitVal::new(w, x)],
                "{s}"
            );
        }
        let n = (BigInt::from(1) << 181u32) + BigInt::from(3);
        assert_eq!(literal(&n.to_string(), 182).unwrap()[0].n, n);
        for (s, w) in [
            ("255", 7),
            ("4'b10000", 8),
            ("'", 1),
            ("0x", 4),
            ("8'b2", 8),
            ("8'hxx", 4),
            ("-1", 8),
            ("", 1),
            ("0'd0", 4),
        ] {
            assert!(literal(s, w).is_err(), "{s}");
        }
    }
}
