use super::{Backend, Error, ModelValue, Result, Status, native::ffi, query::WireQuery};
use crate::symbolic::formula::Sort;
use bincode::Options;
use serde::{Deserialize, Serialize};
use std::io::{self, Read, Write};

pub(super) const MAX_MESSAGE: u64 = 512 * 1024 * 1024;
const PROTOCOL: u32 = 2;

fn codec() -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(MAX_MESSAGE)
        .reject_trailing_bytes()
}

#[derive(Deserialize)]
struct Request {
    protocol: u32,
    timeout_ms: u64,
    query: WireQuery,
}

#[derive(Serialize)]
struct RequestRef<'a> {
    protocol: u32,
    timeout_ms: u64,
    query: &'a WireQuery,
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
        .serialize(&RequestRef {
            protocol: PROTOCOL,
            timeout_ms,
            query,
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
    exit_status(run(backend))
}

pub fn worker_pool_main(backend: Backend) -> std::process::ExitCode {
    exit_status(serve_frames(
        backend,
        io::stdin().lock(),
        io::stdout().lock(),
    ))
}

fn exit_status(result: Result<()>) -> std::process::ExitCode {
    match result {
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
    io::stdout().write_all(&solve(backend, bytes)?)?;
    Ok(())
}

pub(super) fn frame_size(header: [u8; 8]) -> io::Result<usize> {
    match u64::from_le_bytes(header) {
        n @ 1..=MAX_MESSAGE => Ok(n as usize),
        n => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("invalid frame length {n}"),
        )),
    }
}

fn serve_frames(backend: Backend, mut input: impl Read, mut output: impl Write) -> Result<()> {
    loop {
        let mut header = [0; 8];
        match input.read(&mut header) {
            Ok(0) => return Ok(()), // EOF is clean only between frames.
            Ok(n) => input.read_exact(&mut header[n..])?,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.into()),
        }
        let mut request = vec![0; frame_size(header)?];
        input.read_exact(&mut request)?;
        let bytes = solve(backend, request)?;
        output.write_all(&(bytes.len() as u64).to_le_bytes())?;
        output.write_all(&bytes)?;
        output.flush()?;
    }
}

fn solve(backend: Backend, bytes: Vec<u8>) -> Result<Vec<u8>> {
    let request: Request = codec()
        .deserialize(&bytes)
        .map_err(|e| Error(e.to_string()))?;
    drop(bytes);
    if request.protocol != PROTOCOL || request.timeout_ms == 0 {
        return Err(Error("invalid worker protocol or timeout".into()));
    }
    let nodes = request.query.validate()?;
    let WireQuery {
        nodes: wire_nodes,
        assertions,
        observations,
    } = request.query;
    drop(wire_nodes);
    let answer = ffi::native_solve(
        backend.code(),
        &nodes,
        &assertions,
        &observations,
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
    codec().serialize(&reply).map_err(|e| Error(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::formula::Formula;

    #[test]
    fn frame_boundary_eof_is_clean_but_invalid_frames_fail_closed() {
        let serve = |input: &[u8]| serve_frames(Backend::Z3, input, io::sink());
        serve(&[]).unwrap();
        for input in [
            &[1, 0][..],
            &0u64.to_le_bytes(),
            &(MAX_MESSAGE + 1).to_le_bytes(),
            &1u64.to_le_bytes(),
            &[1, 0, 0, 0, 0, 0, 0, 0, 255],
        ] {
            assert!(serve(input).is_err());
        }
    }

    #[test]
    fn malformed_or_nondefinite_replies_never_supply_a_model() {
        let mut f = Formula::default();
        let bit = f.bits(1, 0);
        let query = super::super::Query::new(&[], &[bit]).unwrap();
        for (protocol, status, values) in [
            (PROTOCOL + 1, Status::Unsat, vec![]),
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
