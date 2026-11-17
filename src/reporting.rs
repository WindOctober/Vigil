//! Structured checker feedback; never an agent-authored verdict.
use crate::liveness;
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

/// Feedback distinguishes local witnesses, possible bad SCCs, and proved claims.
pub fn feedback(report: &liveness::Report) -> Value {
    json!({
        "verdict": format!("{:?}", report.verdict),
        "conditional_on": {
            "input_domain": report.coverage.input_domain,
            "net_semantics": report.coverage.net_semantics,
            "clocking": report.coverage.clocking,
            "initial_boundary":format!("{:?}",report.coverage.initial_state),
            "initialization": report.coverage.initialization.as_ref().map(|init| json!({
                "source": format!("{:?}", init.source),
                "uninitialized": format!("{:?}", init.uninitialized),
                "source_initial_processes": init.initial_processes,
                "source_assumptions": init.source_assumptions,
                "boundary_assumptions": init.boundary_assumptions,
                "protocol_steps": init.protocol_steps,
                "premise": init.premise,
                "warnings": init.warnings,
            })),
            "sampled_assumptions":report.coverage.sampled_assumptions,
            "persistent_assumptions":report.coverage.persistent_assumptions,
            "clock_progress":"configured clock advancement or a source strong-next premise requires continued target-clock sampling",
            "execution_model":"atomic settled-input steps",
            "fair_environment_nonemptiness":"not established"
        },
        "coverage": {
            "verdict":format!("{:?}",report.coverage.verdict),
            "checks":report.coverage.checks.iter().map(|c| json!({
                "name":c.name, "transition":c.transition.map(|t| t.to_string()),
                "obligation":format!("{:?}",c.obligation), "status":c.answer.status,
                "winner":c.answer.winner, "local_witness":witness(&c.witness),
                "proof_observations":c.proof_witness.iter().map(|v| json!({
                    "name":v.name, "frame":format!("{:?}",v.frame), "bits":v.bits
                })).collect::<Vec<_>>()
            })).collect::<Vec<_>>()
        },
        "components":report.components,
        "possible_bad_components":report.bad_components,
        "progress_checks":report.checks.iter().map(|c| json!({
            "name":c.name, "classification_query":c.classification,
            "status":c.answer.status, "winner":c.answer.winner,
            "local_witness":witness(&c.witness)
        })).collect::<Vec<_>>(),
        "witness_interpretation":"Local coverage/ranking failures do not establish reachability or an infinite RTL counterexample. SCCs are candidates, not validated lassos."
    })
}

impl serde::Serialize for crate::verification::outcome::CheckResult {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use crate::verification::outcome::CheckResult;
        let value = match self {
            CheckResult::Proof(report) => feedback(report),
            CheckResult::Rejected(error) => json!({
                "verdict":"RejectedInput", "detail":error,
                "classification":"invalid_or_unsupported_certificate_not_rtl_counterexample"
            }),
        };
        value.serialize(serializer)
    }
}
impl serde::Serialize for crate::verification::outcome::TaskResult {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Single(result) => result.serialize(serializer),
        }
    }
}
