//! Agent-visible values of bound proof observations, separate from RTL signals.
use super::Frame;
use crate::solver::{Error, ModelValue, Result};
use crate::symbolic::formula::Term;
use crate::symbolic::transition::TransitionSystem;
use crate::vir::Design;

#[derive(Clone, Debug)]
pub struct ProofValue {
    pub name: String,
    pub frame: Frame,
    pub bits: String,
}

pub(crate) fn terms(system: &TransitionSystem, post: bool) -> Vec<Term> {
    system
        .observations
        .values()
        .flat_map(|(before, after)| {
            let mut terms = vec![before.payload(), before.special()];
            if post {
                terms.extend([after.payload(), after.special()]);
            }
            terms
        })
        .collect()
}

pub(crate) fn decode(
    design: &Design,
    system: &TransitionSystem,
    post: bool,
    model: &[ModelValue],
) -> Result<Vec<ProofValue>> {
    let mut values = Vec::new();
    let mut pairs = model.chunks_exact(2);
    for &id in system.observations.keys() {
        for frame in [Frame::Before, Frame::After]
            .into_iter()
            .take(if post { 2 } else { 1 })
        {
            let Some([ModelValue::Bits(payload), ModelValue::Bits(special)]) = pairs.next() else {
                return Err(Error("invalid proof-observation witness rails".into()));
            };
            let bits = payload
                .bytes()
                .zip(special.bytes())
                .map(|(p, s)| match (s, p) {
                    (b'0', b'0') => '0',
                    (b'0', b'1') => '1',
                    (b'1', b'0') => 'x',
                    _ => 'z',
                })
                .collect();
            values.push(ProofValue {
                name: design.variable(id).name.clone(),
                frame,
                bits,
            });
        }
    }
    Ok(values)
}
