//! Shared local SMT queries and four-state witnesses. Observing auxiliary values
//! does not establish their update semantics or make a local witness reachable.
use crate::solver::{Answer, Error, ModelValue, Portfolio, Query, Result, Status};
use crate::symbolic::formula::BoolTerm;
use crate::symbolic::transition::TransitionSystem;
use crate::vir::{Design, SignalId, VariableId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Frame {
    Before,
    After,
}

#[derive(Clone, Debug)]
pub struct SignalValue {
    pub signal: SignalId,
    pub name: String,
    pub frame: Frame,
    /// Exact-width, most-significant-first digits in {0, 1, x, z}.
    pub bits: String,
}

#[derive(Clone, Debug)]
pub struct ProofValue {
    pub name: String,
    pub frame: Frame,
    pub bits: String,
}

pub(crate) struct Checked {
    pub answer: Answer,
    pub witness: Vec<SignalValue>,
    pub proof_witness: Vec<ProofValue>,
}

#[derive(Clone, Copy)]
enum Subject {
    Signal(SignalId),
    Proof(VariableId),
}

pub(crate) fn check(
    design: &Design,
    system: &TransitionSystem,
    solver: &Portfolio,
    assertions: &[BoolTerm],
    post: bool,
) -> Result<Checked> {
    let signals = system
        .updates
        .iter()
        .map(|u| (u.signal, &u.before, &u.after))
        .chain(
            system
                .inputs
                .iter()
                .map(|i| (i.signal, &i.before, &i.sampled)),
        )
        .map(|(id, before, after)| (Subject::Signal(id), before, after));
    let proof = system
        .observations
        .iter()
        .map(|(&id, (before, after))| (Subject::Proof(id), before, after));
    let observations: Vec<_> = signals
        .chain(proof)
        .flat_map(|(id, before, after)| {
            [(id, Frame::Before, before), (id, Frame::After, after)]
                .into_iter()
                .take(if post { 2 } else { 1 })
        })
        .collect();
    let terms: Vec<_> = observations
        .iter()
        .flat_map(|(_, _, value)| [value.payload(), value.special()])
        .collect();
    let answer = solver.check(&Query::new(assertions, &terms)?)?;
    let mut witness = Vec::new();
    let mut proof_witness = Vec::new();
    if answer.status == Status::Sat {
        // The solver protocol already validates model count, widths, and digits.
        for ((subject, frame, _), rails) in
            observations.into_iter().zip(answer.model.chunks_exact(2))
        {
            let [ModelValue::Bits(payload), ModelValue::Bits(special)] = rails else {
                return Err(Error("expected a two-rail bit-vector observation".into()));
            };
            let bits = digits(payload, special);
            match subject {
                Subject::Signal(signal) => witness.push(SignalValue {
                    signal,
                    name: design.signal(signal).name.clone(),
                    frame,
                    bits,
                }),
                Subject::Proof(variable) => proof_witness.push(ProofValue {
                    name: design.variable(variable).name.clone(),
                    frame,
                    bits,
                }),
            }
        }
    }
    Ok(Checked {
        answer,
        witness,
        proof_witness,
    })
}

pub(super) fn digits(payload: &str, special: &str) -> String {
    payload
        .bytes()
        .zip(special.bytes())
        .map(|(p, s)| match (s, p) {
            (b'0', b'0') => '0',
            (b'0', b'1') => '1',
            (b'1', b'0') => 'x',
            _ => 'z',
        })
        .collect()
}
