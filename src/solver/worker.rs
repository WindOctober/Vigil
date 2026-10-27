use super::{Backend, Error, ModelValue, Result, Status, native::ffi, query::WireQuery};
use crate::symbolic::formula::Sort;
use bincode::Options;
use serde::{Deserialize, Serialize};
use std::io::{Read, Write};

pub(super) const MAX_MESSAGE: u64 = 128 * 1024 * 1024;
const PROTOCOL: u32 = 1;

fn codec() -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(MAX_MESSAGE)
        .reject_trailing_bytes()
}

#[derive(Serialize, Deserialize)]
struct Request {
    protocol: u32,
    timeout_ms: u64,
    query: WireQuery,
}

#[derive(Serialize, Deserialize)]
struct Reply {
    protocol: u32,
    status: Status,
    values: Vec<String>,
    reason: String,
    version: String,
}

pub(super) fn encode(query: &WireQuery, timeout_ms: u64) -> Result<Vec<u8>> {
    codec()
        .serialize(&Request {
            protocol: PROTOCOL,
            timeout_ms,
            query: query.clone(),
        })
        .map_err(|e| Error(e.to_string()))
}

pub(super) fn decode(
    bytes: &[u8],
    query: &WireQuery,
) -> Result<(Status, Vec<ModelValue>, String, String)> {
    let reply: Reply = codec()
        .deserialize(bytes)
        .map_err(|e| Error(format!("invalid worker reply: {e}")))?;
    if reply.protocol != PROTOCOL
        || !matches!(reply.status, Status::Sat | Status::Unsat | Status::Unknown)
    {
        return Err(Error("invalid worker protocol/status".into()));
    }
    if reply.status != Status::Sat && !reply.values.is_empty() {
        return Err(Error("model without SAT".into()));
    }
    if reply.status == Status::Sat && reply.values.len() != query.observations.len() {
        return Err(Error("incomplete model".into()));
    }
    let mut values = Vec::new();
    for (value, &id) in reply.values.into_iter().zip(&query.observations) {
        values.push(match query.nodes[id as usize].0 {
            Sort::Bool if value == "true" || value == "false" => ModelValue::Bool(value == "true"),
            Sort::Bits(w)
                if value.len() == w as usize && value.bytes().all(|b| b == b'0' || b == b'1') =>
            {
                ModelValue::Bits(value)
            }
            _ => return Err(Error("malformed model value".into())),
        });
    }
    Ok((reply.status, values, reply.reason, reply.version))
}

/// Internal same-binary worker entry. Formula construction and solving use native
/// APIs; only a bounded binary DAG/message protocol crosses the process boundary.
pub fn worker_main(backend: Backend) -> std::process::ExitCode {
    match run(backend) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("solver worker: {error}");
            std::process::ExitCode::FAILURE
        }
    }
}

fn run(backend: Backend) -> Result<()> {
    let mut bytes = Vec::new();
    std::io::stdin()
        .take(MAX_MESSAGE + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| Error(e.to_string()))?;
    if bytes.len() as u64 > MAX_MESSAGE {
        return Err(Error("worker request too large".into()));
    }
    let request: Request = codec()
        .deserialize(&bytes)
        .map_err(|e| Error(e.to_string()))?;
    if request.protocol != PROTOCOL || request.timeout_ms == 0 {
        return Err(Error("invalid worker protocol or timeout".into()));
    }
    let nodes = request.query.validate()?;
    let answer = ffi::native_solve(
        backend.code(),
        &nodes,
        &request.query.assertions,
        &request.query.observations,
        request.timeout_ms,
    )
    .map_err(|e| Error(e.to_string()))?;
    let status = match answer.status {
        0 => Status::Unknown,
        1 => Status::Sat,
        2 => Status::Unsat,
        _ => return Err(Error("invalid native status".into())),
    };
    let reply = Reply {
        protocol: PROTOCOL,
        status,
        values: answer.values,
        reason: answer.reason,
        version: answer.version,
    };
    let bytes = codec()
        .serialize(&reply)
        .map_err(|e| Error(e.to_string()))?;
    std::io::stdout()
        .write_all(&bytes)
        .map_err(|e| Error(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::formula::Formula;

    #[test]
    fn malformed_or_nondefinite_replies_never_supply_a_model() {
        let mut f = Formula::default();
        let bit = f.bits(1, 0);
        let query = super::super::Query::new(&f, &[], &[bit]).unwrap();
        for (protocol, status, values) in [
            (2, Status::Unsat, vec![]),
            (PROTOCOL, Status::Cancelled, vec![]),
            (PROTOCOL, Status::Error, vec![]),
            (PROTOCOL, Status::Sat, vec![]),
            (PROTOCOL, Status::Sat, vec!["true".into()]),
            (PROTOCOL, Status::Sat, vec!["00".into()]),
            (PROTOCOL, Status::Sat, vec!["x".into()]),
            (PROTOCOL, Status::Unsat, vec!["0".into()]),
            (PROTOCOL, Status::Unknown, vec!["0".into()]),
        ] {
            let reply = Reply {
                protocol,
                status,
                values,
                reason: String::new(),
                version: String::new(),
            };
            let bytes = codec().serialize(&reply).unwrap();
            assert!(decode(&bytes, &query.wire).is_err());
        }
        let reply = Reply {
            protocol: PROTOCOL,
            status: Status::Unknown,
            values: vec![],
            reason: "resource limit".into(),
            version: String::new(),
        };
        let mut bytes = codec().serialize(&reply).unwrap();
        assert_eq!(decode(&bytes, &query.wire).unwrap().0, Status::Unknown);
        bytes.push(0);
        assert!(decode(&bytes, &query.wire).is_err());
    }
}
