//! Structured checker feedback; never an agent-authored verdict.
use crate::verification::SignalValue;
use serde_json::{Value, json};

fn witness(values: &[SignalValue]) -> Value {
    Value::Array(
        values
            .iter()
            .map(|v| {
                json!({
                    "name":v.name, "frame":format!("{:?}",v.frame), "bits":v.bits
                })
            })
            .collect(),
    )
}

fn proof_witness(values: &[crate::verification::ProofValue]) -> Value {
    Value::Array(
        values
            .iter()
            .map(|v| {
                json!({
                    "name":v.name, "frame":format!("{:?}",v.frame), "bits":v.bits
                })
            })
            .collect(),
    )
}

/// Component feedback is explicitly scoped; coverage is not an RTL property proof.
pub fn coverage(report: &crate::verification::Report) -> Value {
    json!({
        "component": "abstraction_coverage",
        "property_proved": false,
        "deferred_temporal_assumptions": report.deferred_temporal_assumptions,
        "verdict": format!("{:?}", report.verdict),
        "conditional_on": {
            "input_domain": report.input_domain,
            "net_semantics": report.net_semantics,
            "clocking": report.clocking,
            "initial_boundary": format!("{:?}", report.initial_state),
            "initialization": report.initialization.as_ref().map(|init| json!({
                "source": format!("{:?}", init.source),
                "uninitialized": format!("{:?}", init.uninitialized),
                "source_initial_processes": init.initial_processes,
                "symbolic_random_initial_draws": init.symbolic_random_initial_draws,
                "source_assumptions": init.source_assumptions,
                "boundary_assumptions": init.boundary_assumptions,
                "protocol_steps": init.protocol_steps,
                "premise": init.premise,
                "warnings": init.warnings,
            })),
            "persistent_assumptions": report.persistent_assumptions,
            "sampled_assumptions": report.sampled_assumptions,
        },
        "checks": report.checks.iter().map(|c| json!({
            "name": c.name, "transition": c.transition.map(|t| t.to_string()),
            "obligation": format!("{:?}", c.obligation), "status": c.answer.status,
            "winner": c.answer.winner, "local_witness": witness(&c.witness),
            "proof_observations": proof_witness(&c.proof_witness),
        })).collect::<Vec<_>>(),
        "witness_interpretation": "Local coverage failures do not establish reachability or an infinite RTL counterexample."
    })
}
