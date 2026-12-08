//! Constrain concrete-trace initial pins alongside the product's startup initialization.
use super::*;

pub(super) fn state(
    f: &mut Formula,
    solver: &Portfolio,
    init: &BoolTerm,
    b: &Boundary,
    io: &Interface,
    sets: &Assignments,
) -> Result<(Vec<V>, &'static str), String> {
    let pins = Overrides::parse(io, b, sets, true)?;
    let mut constraint = init.clone();
    let mut defaults = vec![];
    for (i, (t, _)) in b.iter().enumerate() {
        let default = pins.overlay(i, V::zero(t.sort()));
        if pins.values.contains_key(&i) {
            let val = default.to_term(f);
            let eq = f.eq(t.clone(), val);
            constraint = f.and(constraint, eq);
        } else if let Some(entries) = pins.elements.get(&i) {
            for (k, v) in entries {
                let k = k.term(f);
                let read = f.select(t.clone(), k);
                let val = v.term(f);
                let eq = f.eq(read, val);
                constraint = f.and(constraint, eq);
            }
        }
        defaults.push(default);
    }
    let roots = std::iter::once(constraint.clone().into())
        .chain(b.iter().map(|(a, _)| a.clone()))
        .collect::<Vec<_>>();
    let dag = CompiledDag::new(&roots)?;
    let pre = &dag.roots[1..];
    let defaults = pre.iter().copied().zip(defaults).collect::<Vec<_>>();
    if let Ok(vals) = dag.run(&[], &dag.conjuncts(dag.roots[0]), &defaults)
        && vals[dag.roots[0]] == Some(V::Bool(true))
        && let Some(state) = pre
            .iter()
            .map(|&i| vals[i].clone())
            .collect::<Option<Vec<_>>>()
    {
        return Ok((state, "ground"));
    }
    // SMT models expose scalars only. Constrain every array in the *same* query
    // before projecting the scalars, including any requested element overrides.
    let scalars: Vec<_> = b
        .iter()
        .filter(|(t, _)| !matches!(t.sort(), Sort::Array { .. }))
        .map(|(a, _)| a.clone())
        .collect();
    for special in [false, true] {
        let mut assertions = vec![constraint.clone()];
        let mut arrays = BTreeMap::new();
        let mut retry = false;
        for (i, (t, _)) in b.iter().enumerate() {
            if let Sort::Array { index, element } = t.sort() {
                let default = match t.node() {
                    Node::ConstArray(s) => BitVal::binary(s),
                    _ => {
                        let x = io.special[i] && !pins.values.contains_key(&i);
                        retry |= x;
                        BitVal::new(element, if x && special { -1 } else { 0 })
                    }
                };
                let v = pins.overlay(i, V::Array(Rc::new(GroundArray::new(index, default))));
                let val = v.to_term(f);
                assertions.push(f.eq(t.clone(), val));
                arrays.insert(i, v);
            }
        }
        let answer = Query::new(&assertions, &scalars)
            .and_then(|q| solver.check(&q))
            .map_err(|e| e.to_string())?;
        match answer.status {
            Status::Sat => {
                if answer.model.len() != scalars.len() {
                    return Err("incomplete initial model".into());
                }
                let mut model = answer.model.iter();
                let state = b
                    .iter()
                    .enumerate()
                    .map(|(i, (t, _))| {
                        if let Some(v) = arrays.remove(&i) {
                            Ok(v)
                        } else {
                            match (model.next(), t.sort()) {
                                (Some(ModelValue::Bool(b)), Sort::Bool) => Ok(V::Bool(*b)),
                                (Some(ModelValue::Bits(s)), Sort::Bits(w))
                                    if s.len() == w as usize
                                        && s.bytes().all(|c| matches!(c, b'0' | b'1')) =>
                                {
                                    Ok(V::Bits(BitVal::binary(s)))
                                }
                                _ => Err("invalid initial model rail".into()),
                            }
                        }
                    })
                    .collect::<Result<_, String>>()?;
                return Ok((state, "smt"));
            }
            Status::Unsat if !special && retry => continue,
            Status::Unsat if !arrays.is_empty() => {
                return Err(
                    "initial constraint unsatisfied with uniform array defaults; specify array entries in init:"
                        .into(),
                );
            }
            status => return Err(format!("initial constraint: {status:?}")),
        }
    }
    unreachable!()
}
