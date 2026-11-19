//! Optional orchestration: fixed logical contract plus untrusted candidate transport.
//! Neither the logical kernel nor the transport depends on RTL initialization.
use super::{
    reduction::{self, Contract, Proposal},
    spot::Spot,
};
use crate::{llm, solver::Portfolio};
use std::path::Path;

pub fn run(
    original: &Contract,
    context: &serde_json::Value,
    config: &llm::Config,
    spot: &Spot,
    directory: &Path,
    max_checks: usize,
) -> Result<llm::session::RunReport, String> {
    let instructions = format!(
        "{}\n\nFixed host context:\n{}",
        include_str!("reduction_prompt.md"),
        serde_json::to_string_pretty(context).map_err(|e| e.to_string())?
    );
    let mut check = |text: &str| {
        let checked = serde_json::from_str::<Proposal>(text)
            .map_err(|e| e.to_string())
            .and_then(|p| reduction::check(original, &p, spot));
        match checked {
            Ok(checked) => llm::session::CheckResult {
                accepted: true,
                feedback: checked.describe(),
            },
            Err(error) => llm::session::CheckResult {
                accepted: false,
                feedback: serde_json::json!({"component":"logical_reduction","property_proved":false,"error":error}),
            },
        }
    };
    llm::session::run_turn(
        &instructions,
        config,
        &mut check,
        &std::env::current_exe().map_err(|e| e.to_string())?,
        directory,
        max_checks,
        llm::codex::Turn::Start,
    )
}

/// The reduction is immutable in this turn. The session id selects conversation
/// history, never certificate bytes, assumptions, or a verification verdict.
pub fn graph(
    task: &crate::verification::task::Task,
    checked: &reduction::CheckedReduction,
    thread: &str,
    config: &llm::Config,
    solver: &Portfolio,
    root: &Path,
    max_checks: usize,
) -> Result<llm::session::RunReport, String> {
    let context = root.join("rtl");
    crate::workspace::write_context(task, &context)?;
    let joint = super::reactivity::plan(
        &checked
            .assumptions()
            .clone()
            .implies(checked.target().clone()),
    )?;
    let instructions = format!(
        "Continue the accepted logical reduction in this same session. This is a NEW workspace. Write annotated SystemVerilog, not JSON, to candidate.txt in the current workspace. Read the fixed RTL sources, scope, and startup from {}. Verify each clause of the joint environment -> target on the same run: {:?}. Checked reduction: {}.\n\
    Nodes must cover initialization and successors for every global phase. On a candidate bad suffix, FG restrictions hold at every target sample. Across every internal SCC edge the rank must be known and nonincreasing; choose a required recurrent event on which it strictly decreases (the sampling edge if none is required). May omit a rank if a required event is impossible in that SCC. A local rank failure is not necessarily reachable: inspect the reported history values and, if appropriate, propose an inductive vig_invariant rather than changing the rank. The fixed source context lists graph_history bindings; use these or checked reduction histories as read-only aliases where needed. Do not change RTL. Use the checker and refine until accepted or budget exhausted.\n{}",
        context.canonicalize().map_err(|e| e.to_string())?.display(),
        joint
            .iter()
            .map(|c| c.formula.to_string())
            .collect::<Vec<_>>(),
        checked.describe(),
        format_args!(
            "{}\n{}",
            include_str!("../../docs/abstraction-model.md"),
            include_str!("lasso_prompt.md")
        )
    );
    let mut check = |text: &str| match task.check_liveness(text, checked, solver) {
        Ok(report) => llm::session::CheckResult {
            accepted: report.property_proved || report.property_refuted,
            feedback: serde_json::json!(report),
        },
        Err(e) => llm::session::CheckResult {
            accepted: false,
            feedback: serde_json::json!({"property_proved":false,"error":e}),
        },
    };
    llm::session::run_turn(
        &instructions,
        config,
        &mut check,
        &std::env::current_exe().map_err(|e| e.to_string())?,
        &root.join("graph"),
        max_checks,
        llm::codex::Turn::Resume(thread),
    )
}
