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

pub(crate) fn extract_witness(
    design: &Design,
    graph: &crate::abstraction::Graph,
    system: &TransitionSystem,
    solver: &Portfolio,
    assertions: &[BoolTerm],
    post: bool,
    answer: Answer,
) -> Result<Checked> {
    debug_assert_eq!(answer.status, Status::Sat);
    // Phase 2 (SAT counterexample only): extract a local witness. For large
    // designs, restrict signal observations to the cone-live variables so
    // witness extraction never blows up on unrelated datapaths.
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
    let proof = graph.observations().iter().flat_map(|obs| {
        let (before, after) = &system.observations[&obs.variable];
        let id = Subject::Proof(obs.variable);
        let schedule = obs.kind == "schedule_before";
        [
            (!schedule || post).then_some((id, Frame::Before, before)),
            (!schedule && post).then_some((id, Frame::After, after)),
        ]
        .into_iter()
        .flatten()
    });
    let all_observations: Vec<_> = signals
        .flat_map(|(id, before, after)| {
            [(id, Frame::Before, before), (id, Frame::After, after)]
                .into_iter()
                .take(if post { 2 } else { 1 })
        })
        .chain(proof)
        .filter(|(_, _, v)| {
            !matches!(
                v.payload().sort(),
                crate::symbolic::formula::Sort::Array { .. }
            )
        })
        .collect();
    let observe_query =
        |obs: &[(Subject, Frame, &crate::symbolic::logic::Logic)]| -> Result<Option<Checked>> {
            if obs.is_empty() {
                return Ok(None);
            }
            let terms: Vec<_> = obs
                .iter()
                .flat_map(|(_, _, value)| [value.payload(), value.special()])
                .collect();
            let Ok(query) = Query::new(assertions, &terms) else {
                return Ok(None);
            };
            let Ok(wit_answer) = solver.check(&query) else {
                return Ok(None);
            };
            if wit_answer.status != Status::Sat {
                return Ok(None);
            }
            let mut witness = Vec::new();
            let mut proof_witness = Vec::new();
            for ((subject, frame, _), rails) in obs.iter().zip(wit_answer.model.chunks_exact(2)) {
                let [ModelValue::Bits(payload), ModelValue::Bits(special)] = rails else {
                    return Err(Error("expected a two-rail bit-vector observation".into()));
                };
                let bits = digits(payload, special);
                match subject {
                    Subject::Signal(signal) => witness.push(SignalValue {
                        signal: *signal,
                        name: design.signal(*signal).name.clone(),
                        frame: *frame,
                        bits,
                    }),
                    Subject::Proof(variable) => proof_witness.push(ProofValue {
                        name: design.variable(*variable).name.clone(),
                        frame: *frame,
                        bits,
                    }),
                }
            }
            Ok(Some(Checked {
                answer: wit_answer,
                witness,
                proof_witness,
            }))
        };
    if all_observations.len() <= 128
        && let Some(checked) = observe_query(&all_observations)?
    {
        return Ok(checked);
    }
    let sliced = Query::slice_assertions(assertions)?;
    let roots: Vec<_> = sliced.iter().map(|t| t.as_ref().clone()).collect();
    let live: std::collections::HashSet<_> = crate::symbolic::formula::reachable(&roots)
        .into_iter()
        .filter(|t| matches!(t.node(), crate::symbolic::formula::Node::Input(_)))
        .cloned()
        .collect();
    // If either boundary is cone-live, keep the pair: a post-only value must
    // not masquerade as an unchanged signal in the compact step report.
    let live_signals: std::collections::BTreeSet<_> = all_observations
        .iter()
        .filter_map(|(subject, _, v)| match subject {
            Subject::Signal(s) if live.contains(&v.payload()) || live.contains(&v.special()) => {
                Some(*s)
            }
            _ => None,
        })
        .collect();
    let cone_observations: Vec<_> = all_observations
        .into_iter()
        .filter(|(subject, _, _)| match subject {
            Subject::Signal(s) => live_signals.contains(s),
            Subject::Proof(_) => true,
        })
        .collect();
    if let Some(checked) = observe_query(&cone_observations)? {
        return Ok(checked);
    }
    Ok(Checked {
        answer,
        witness: Vec::new(),
        proof_witness: Vec::new(),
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
