//! Bind startup expressions without selecting a verification policy.
use crate::initialization::{ResolvedSequence, Sequence};
use crate::vir::{Design, ExprId};
pub(super) fn source(sequence: &Sequence) -> Result<String, String> {
    if !(2..=257).contains(&sequence.steps.len()) {
        return Err("startup requires 2..257 settled boundaries".into());
    }
    if !sequence.steps[0].hold.is_empty() {
        return Err("the first startup boundary has no predecessor to hold".into());
    }
    let mut source = sequence.scope.as_ref().map_or_else(String::new, |scope| {
        format!("(* vig_scope={} *) ", serde_json::to_string(scope).unwrap())
    });
    source.push_str("module Startup;\n");
    for (i, step) in sequence.steps.iter().enumerate() {
        // Each field is an expression, not a second source file or certificate.
        if step.assume.trim().is_empty() || step.assume.contains([';', '`', '\0']) {
            return Err(
                "startup assume must contain one SV expression without preprocessing".into(),
            );
        }
        source.push_str(&format!(
            "(* vig_node *) property Boundary{i}; ({}); endproperty\n",
            step.assume
        ));
    }
    source.push_str("endmodule\n");
    Ok(source)
}

pub(super) fn resolve(
    sequence: &Sequence,
    design: &Design,
    predicates: Vec<ExprId>,
) -> Result<ResolvedSequence, String> {
    let holds = sequence
        .steps
        .iter()
        .map(|step| {
            step.hold
                .iter()
                .map(|name| {
                    let ids: Vec<_> = design
                        .top_input_signals()
                        .filter(|id| design.signal(*id).name == *name)
                        .collect();
                    match ids.as_slice() {
                        [id] => Ok(*id),
                        _ => Err(format!(
                            "startup hold must select one top-level input: {name}"
                        )),
                    }
                })
                .collect::<Result<Vec<_>, String>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ResolvedSequence {
        uninitialized: sequence.uninitialized,
        predicates,
        holds,
    })
}
