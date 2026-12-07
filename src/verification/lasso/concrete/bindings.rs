//! Bind trace targets to design identities and product rails before repeating a run.
use super::*;
struct Signal<'a> {
    port: usize,
    ty: &'a VirType,
    data: bool,
    clock: Option<usize>,
}
pub(super) struct Interface<'a> {
    names: BTreeMap<String, Option<Signal<'a>>>,
    scope: String,
    pub(super) labels: Vec<String>,
    pub(super) special: Vec<bool>,
    phases: Vec<(usize, Option<usize>)>,
    pub(super) data: Vec<usize>,
    pub(super) clocks: Vec<Term>,
    pub(super) choices: BTreeMap<String, Term>,
}
impl<'a> Interface<'a> {
    pub(super) fn new(
        d: &'a Design,
        g: &Graph,
        s: &TransitionSystem,
        b: &Boundary,
        p: &Product,
    ) -> Result<Self, String> {
        let cm = s.clock_model.as_ref().unwrap();
        let mut names: BTreeMap<_, _> = d
            .signals()
            .iter()
            .map(|sig| (qualified_name(d, sig.scope, &sig.name), None))
            .collect();
        let mut data = vec![];
        let mut labels = b
            .iter()
            .enumerate()
            .map(|(i, (t, _))| match t.node() {
                Node::Input(n) => n.clone(),
                _ => format!("boundary[{i}]"),
            })
            .collect::<Vec<_>>();
        let mut special = vec![false; b.len()];
        let mut cursor = 0usize;
        let mut take_pair = |a: &Logic, z: &Logic| -> usize {
            let port = cursor;
            debug_assert_eq!(b[port], (a.payload(), z.payload()));
            debug_assert_eq!(b[port + 1], (a.special(), z.special()));
            special[port + 1] = true;
            cursor += 2;
            port
        };
        let mut record_signal =
            |port: usize, name: String, ty: &'a VirType, input: bool, clock: Option<usize>| {
                let data_input = input && clock.is_none();
                if data_input {
                    data.push(port);
                }
                labels[port] = name.clone();
                labels[port + 1] = format!("{name}.special");
                names.insert(
                    name,
                    Some(Signal {
                        port,
                        ty,
                        data: data_input,
                        clock,
                    }),
                );
            };
        let signals = || {
            s.updates
                .iter()
                .map(|u| (u.signal, &u.before, &u.after, false))
                .chain(
                    s.inputs
                        .iter()
                        .map(|i| (i.signal, &i.before, &i.sampled, true)),
                )
        };
        for arrays in [false, true] {
            for (id, a, z, input) in signals() {
                if matches!(a.payload().sort(), Sort::Array { .. }) != arrays {
                    continue;
                }
                let port = take_pair(a, z);
                let sig = d.signal(id);
                record_signal(
                    port,
                    qualified_name(d, sig.scope, &sig.name),
                    &sig.ty,
                    input,
                    cm.clocks.iter().position(|c| c.signal == id),
                );
            }
        }
        let mut ghost_ports = Vec::with_capacity(g.ghosts().len());
        for ghost in g.ghosts() {
            let (a, z) = &s.observations[&ghost.variable];
            ghost_ports.push((take_pair(a, z), &ghost.name));
        }
        for h in &s.histories {
            take_pair(&h.before, &h.after);
        }
        for (id, v) in &s.rigid_locals {
            let port = take_pair(v, v);
            let var = d.variable(*id);
            record_signal(
                port,
                qualified_name(d, var.scope, &var.name),
                &var.ty,
                false,
                None,
            );
        }
        for (port, name) in ghost_ports {
            labels[port] = name.clone();
            labels[port + 1] = format!("{name}.special");
        }
        let mut phases = vec![];
        for c in &cm.clocks {
            let sig = d.signal(c.signal);
            let name = qualified_name(d, sig.scope, &sig.name);
            let phase = cursor;
            debug_assert_eq!(b[phase], (c.current.clone(), c.next.clone()));
            labels[phase] = format!("@{name}");
            cursor += 1;
            let gap = c.gap.as_ref().map(|g| {
                let i = cursor;
                debug_assert_eq!(b[i], (g.current.clone(), g.next.clone()));
                labels[i] = format!("@{name}.gap");
                cursor += 1;
                i
            });
            phases.push((phase, gap));
        }
        for (name, (a, z)) in &p.cells {
            debug_assert_eq!(b[cursor], (a.clone().into(), z.clone().into()));
            labels[cursor] = name.clone();
            cursor += 1;
        }
        debug_assert_eq!(cursor, b.len());
        Ok(Self {
            names,
            scope: qualified_name(d, g.scope(), ""),
            labels,
            special,
            phases,
            data,
            clocks: cm.clocks.iter().map(|c| c.advance.clone().into()).collect(),
            choices: s
                .schedule_choices
                .iter()
                .map(|t| match t.node() {
                    Node::Input(n) => Ok((n.clone(), t.clone())),
                    _ => Err("invalid schedule choice".to_owned()),
                })
                .collect::<Result<_, String>>()?,
        })
    }
    fn signal(&self, k: &str) -> Result<&Signal<'a>, String> {
        let relative = format!("{}{k}", self.scope);
        let val = if let Some(s) = self.names.get(k).or_else(|| self.names.get(&relative)) {
            s
        } else {
            let hits = self
                .names
                .iter()
                .filter(|(n, _)| n.rsplit('.').next() == Some(k))
                .collect::<Vec<_>>();
            match hits.as_slice() {
                [(_, s)] => *s,
                _ => {
                    return Err(format!(
                        "unknown or ambiguous signal {k}; candidates: {:?}",
                        if hits.is_empty() {
                            self.names.keys().take(24).collect()
                        } else {
                            hits.iter().map(|(n, _)| *n).collect::<Vec<_>>()
                        }
                    ));
                }
            }
        };
        val.as_ref()
            .ok_or_else(|| format!("{k} is not input or storage"))
    }
    pub(super) fn clock(&self, k: &str) -> Result<usize, String> {
        self.signal(k)?
            .clock
            .ok_or_else(|| format!("{k} is not a clock"))
    }
}
pub(super) fn known(s: &str, w: u32) -> Result<BitVal, String> {
    let [p, x] = literal(s, w)?;
    if x.n != 0.into() {
        return Err(format!("expected known value: {s}"));
    }
    Ok(p)
}
#[derive(Default)]
pub(super) struct Overrides {
    // Scalar value or whole-array default, by boundary port.
    pub(super) values: BTreeMap<usize, BitVal>,
    pub(super) elements: BTreeMap<usize, BTreeMap<BitVal, BitVal>>,
}
impl Overrides {
    fn set(&mut self, port: usize, key: Option<&BitVal>, v: BitVal) -> Result<(), String> {
        let previous = match key {
            Some(k) => self.elements.entry(port).or_default().insert(k.clone(), v),
            None => self.values.insert(port, v),
        };
        if previous.is_some() {
            Err("duplicate assignment".into())
        } else {
            Ok(())
        }
    }
    pub(super) fn parse(
        io: &Interface,
        b: &Boundary,
        sets: &Assignments,
        initial: bool,
    ) -> Result<Self, String> {
        let mut pins = Self::default();
        for (k, lit) in sets {
            if !initial && io.choices.contains_key(k) {
                continue;
            }
            if let Some(clk) = k.strip_prefix('@') {
                if !initial {
                    return Err("phase and gap overrides require init:".into());
                }
                let gap = clk.strip_suffix(".gap");
                let (phase, counter) = io.phases[io.clock(gap.unwrap_or(clk))?];
                let j = if gap.is_some() {
                    counter.ok_or("clock has no interval gap")?
                } else {
                    phase
                };
                let Sort::Bits(w) = b[j].0.sort() else {
                    unreachable!()
                };
                pins.set(j, None, known(lit, w)?)?;
                continue;
            }
            // Only peel terminal subscripts: an instance name can itself contain [i].
            let mut name = k.as_str();
            let mut indices = vec![];
            while let Some((n, i)) = name.strip_suffix(']').and_then(|s| s.rsplit_once('[')) {
                indices.push(
                    i.parse::<i32>()
                        .map_err(|_| format!("invalid index: {k}"))?,
                );
                name = n;
            }
            let sig = io.signal(name)?;
            if !initial && sig.clock.is_some() {
                return Err(format!("advance clock {k} with @{k}, not an assignment"));
            }
            if !initial && !sig.data {
                return Err(format!("not a primary input: {k}"));
            }
            let j = sig.port;
            let mut key = None;
            let mut leaf = sig.ty;
            let width = match b[j].0.sort() {
                Sort::Bits(w) if indices.is_empty() => w,
                Sort::Array { index, element } => {
                    let indexed = !indices.is_empty();
                    let mut offset = num_bigint::BigInt::from(0);
                    while let VirType::FixedArray { range, element } = leaf {
                        if indexed {
                            let idx = indices.pop().ok_or_else(|| format!("missing index: {k}"))?;
                            if !(range.left.min(range.right)..=range.left.max(range.right))
                                .contains(&idx)
                            {
                                return Err(format!("array index out of bounds: {k}"));
                            }
                            let width =
                                (32 - range.left.abs_diff(range.right).leading_zeros()).max(1);
                            offset = (offset << width) + range.left.abs_diff(idx);
                        }
                        leaf = element;
                    }
                    if !indices.is_empty() {
                        return Err(format!("too many indices: {k}"));
                    }
                    key = indexed.then(|| BitVal::new(index, offset));
                    element
                }
                _ => return Err(format!("invalid trace target: {k}")),
            };
            let [payload, mut special] = literal(lit, width)?;
            if let Sort::Array { element, .. } = b[j + 1].0.sort()
                && element != width
            {
                let mask = crate::symbolic::transition::arrays::special_mask(leaf)
                    .map_err(|e| e.to_string())?;
                let mut compressed = num_bigint::BigInt::from(0);
                for (i, digit) in mask.bytes().rev().enumerate().rev() {
                    let bit = special.n.bit(i as u64);
                    if digit == b'1' {
                        compressed = (compressed << 1) + u8::from(bit);
                    } else if bit {
                        return Err(format!("X/Z on two-state array field: {k}"));
                    }
                }
                special = BitVal::new(element, compressed);
            }
            pins.set(j, key.as_ref(), payload)?;
            pins.set(j + 1, key.as_ref(), special)?;
        }
        Ok(pins)
    }
    pub(super) fn overlay(&self, i: usize, base: V) -> V {
        let value = self.values.get(&i);
        match base {
            V::Array(mut a) => {
                if let Some(d) = value {
                    a = Rc::new(GroundArray::new(a.index, d.clone()));
                }
                if let Some(entries) = self.elements.get(&i) {
                    let a = Rc::make_mut(&mut a);
                    for (k, v) in entries {
                        a.store(k.clone(), v.clone());
                    }
                }
                V::Array(a)
            }
            _ => value.cloned().map(V::Bits).unwrap_or(base),
        }
    }
}
