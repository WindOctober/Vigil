//! Optional orchestration: fixed logical contract plus candidate transport.
//! Neither the logical kernel nor the transport depends on RTL initialization.
use super::{
    reduction::{self, Contract, Proposal},
    spot::TemporalChecker,
};
use crate::verification::composition::{self, CompositionCache};
use crate::{llm, solver::Portfolio, verification::task::LivenessError};
use serde_json::{Value, json};
use std::{path::Path, sync::Arc};

fn reduction_prompt(original: &Contract, context: &serde_json::Value) -> Result<String, String> {
    let mut sections = vec![include_str!("reduction_prompt.md").trim_end()];
    let domains = context["cross_clock_temporal_assumptions"]
        .as_array()
        .into_iter()
        .flatten();
    if context.get("cancellations").is_some()
        || domains.clone().any(|d| d.get("cancellations").is_some())
    {
        sections.push("`disabled_ap` suppresses a new attempt at this sample. `interrupted_ap` cancels older attempts and includes pulses between samples. A prior pulse must not cancel a new request. Preserve each cancellation in its own clause; histories have no implicit reset.");
    }
    if !original.clock_assumptions.is_empty() {
        sections.push("For each cross-clock temporal premise domain, supply one `clock_assumptions` entry with its exact `clock` label, `assumptions`, and optional `histories`. Each domain is a separate sampling word: use only its APs and histories, with history names unique across domains.");
    }
    let conjuncts = [
        &context["source_conjuncts"]["target"],
        &context["source_conjuncts"]["assumptions"],
    ]
    .into_iter()
    .chain(domains.map(|d| &d["source_conjuncts"]))
    .filter_map(serde_json::Value::as_array)
    .flatten();
    if conjuncts.clone().count() > 2 {
        sections.push(r#"If automatic grouping times out, provide e.g. `"groups":{"assumptions":[{"source":[1,3],"reduced":[2]},{"source":[2],"reduced":[1]}]}` (likewise for `target`). Use the context's source numbering. Number reduced top-level conjuncts from 1, left to right, skipping `True`. Cover both sides exactly once; each group must be equivalent. Keep mutually dependent clauses together."#);
        if !original.clock_assumptions.is_empty() {
            sections.push("Within a `clock_assumptions` entry, `groups` is the array of partitions for that word.");
        }
    }
    if conjuncts
        .filter_map(serde_json::Value::as_str)
        .any(|s| s.contains('{'))
    {
        sections.push("Spot PSL source syntax: `{r}!` requires a completed nonempty match; `{r}` also accepts an indefinitely viable prefix. `{r} |-> P` checks P at every match endpoint. `;` concatenates letters, `[*]` repeats, and `&&` intersects equal-length matches. Submit LTL, not PSL.");
    }
    Ok(format!(
        "{}\n\nFixed host context:\n{}",
        sections.join("\n\n"),
        serde_json::to_string(context).map_err(|e| e.to_string())?
    ))
}

pub fn run(
    original: &Contract,
    context: &serde_json::Value,
    config: &llm::Config,
    checker: &dyn TemporalChecker,
    directory: &Path,
    max_checks: usize,
) -> Result<llm::session::RunReport, String> {
    let instructions = reduction_prompt(original, context)?;
    let mut check = |text: &str| {
        let proposal = match serde_json::from_str::<Proposal>(text) {
            Ok(proposal) => proposal,
            Err(error) => {
                return llm::session::CheckResult {
                    accepted: false,
                    feedback: json!({"component":"logical_reduction","property_proved":false,
                        "frontend_error":true,"error":error.to_string()}),
                };
            }
        };
        match reduction::check(original, &proposal, checker) {
            Ok(checked) => llm::session::CheckResult {
                accepted: true,
                feedback: checked.describe(),
            },
            Err(error) => llm::session::CheckResult {
                accepted: false,
                feedback: json!({"component":"logical_reduction","property_proved":false,"error":error}),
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

pub struct GraphContext<'a> {
    pub case: &'a crate::case::Case,
    pub goal: &'a str,
    pub checker: &'a dyn TemporalChecker,
    pub clock_observations: &'a Value,
}

/// Check the graph in a fresh session against the accepted reduction.
pub fn graph(
    host: GraphContext<'_>,
    checked: &reduction::CheckedReduction,
    config: &llm::Config,
    solver: &Portfolio,
    root: &Path,
    max_checks: usize,
) -> Result<llm::session::RunReport, String> {
    let task = host.case.task(host.goal.to_owned())?;
    let context = root.join("rtl");
    crate::workspace::write_context(&task, &context)?;
    let joint = super::reactivity::plan_joint(checked.assumptions(), checked.target())?;
    for (name, text) in [
        ("proof-reference.md", include_str!("graph_reference.md")),
        (
            "proof-witness-reference.md",
            include_str!("graph_witness_reference.md"),
        ),
        (
            "proof-composition-reference.md",
            include_str!("graph_composition_reference.md"),
        ),
    ] {
        std::fs::write(root.join(name), text).map_err(|e| e.to_string())?;
    }
    let clauses: Vec<_> = joint
        .iter()
        .map(super::reactivity::JointObligation::describe)
        .collect();
    let mut domains = Vec::new();
    for d in checked.clock_assumptions() {
        let (units, streett, vacuous) = super::reactivity::plan_assumptions(d.assumptions())?;
        domains.push(serde_json::json!({"clock": d.clock(), "histories":d.describe_histories(),
            "acceptance": super::reactivity::describe_acceptance(&units.fg,&units.gf,&streett,vacuous)}));
    }
    let has_domains = !domains.is_empty();
    let mut contract = json!({"joint_clauses":clauses, "target":checked.target().to_string(),
        "histories":checked.describe_histories()});
    if has_domains {
        contract["clock_assumptions"] = domains.into();
    }
    std::fs::write(
        root.join("proof-task.json"),
        serde_json::to_vec(&contract).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let cross_clock_note = if has_domains {
        " (conjoining all clock_assumptions on the same run)"
    } else {
        ""
    };
    let startup_line = if context.join("startup.json").exists() {
        "- ../../rtl/obligation.txt & ../../rtl/startup.json: initial policy, transition IDs, racing processes, and startup sequence"
    } else {
        "- ../../rtl/obligation.txt: initial policy, transition IDs, and racing processes"
    };
    let instructions = format!(
        "The reduction is accepted; the RTL property is still open. Submit annotated SystemVerilog in candidate.txt to prove every joint clause or refute one on a concrete fair execution{cross_clock_note}. Treat RTL and premises as read-only.

Workspace files:
- ../../proof-task.json: checked histories and joint clauses
- ../../rtl/index.json: target, scope, top, clock schedule, RTL file map, and Verilator config (../../rtl/source-*.sv are copies of ../../rtl/sim.f; read either path, not both)
- ../../rtl/signals.tsv: Slang-elaborated paths (relative to vig_scope), roles (in/reg/wire/var), and types/struct fields (grep on demand; do not cat)
- ../../source-bindings.json: AP bindings, graph_histories, cancellations, local_vars, and clock observations
{startup_line}
- ../../proof-reference.md: core proof syntax, observations, coverage, ranks, and ghosts
- ../../proof-witness-reference.md: consult only for refutations, control-first precheck, or Verilator simulations
- ../../proof-composition-reference.md: consult only to split a hard liveness goal into cached temporal lemmas

Start with the target's control and reset logic. Build small lemmas for the obligations that need them.
On rejection, inspect the focused evidence before changing the proof or witness."
    );
    let canonical_root = root.canonicalize().map_err(|e| e.to_string())?;
    let smt_dir = canonical_root.join("queries");
    std::fs::create_dir(&smt_dir).map_err(|e| e.to_string())?;
    let mut read_roots: Vec<_> = [
        "proof-task.json",
        "source-bindings.json",
        "proof-reference.md",
        "proof-witness-reference.md",
        "proof-composition-reference.md",
        "rtl",
        "queries",
    ]
    .iter()
    .map(|name| canonical_root.join(name))
    .collect();
    read_roots.extend(crate::workspace::simulation_read_roots(&task));
    // Replay may reuse exact SMT answers from this session, never caller-owned answers.
    let cache = Arc::new(crate::solver::SolverCache::new());
    let cached_solver = solver.with_cache(cache);
    let mut leaves = CompositionCache::default();
    let workspace = canonical_root.join("graph/proof");
    let interactive = composition::InteractiveContext {
        workspace: &workspace,
        smt_dir: &smt_dir,
        cached_solver: &cached_solver,
        clock_observations: host.clock_observations,
    };
    let mut verified_bundle = None;
    let mut check_graph_candidate = |text: &str, is_final: bool| {
        verified_bundle = None;
        if text.trim_start().starts_with('{') {
            let (feedback, snapshot) = composition::check_interactive(
                host.case,
                host.goal,
                text,
                host.checker,
                &interactive,
                (!is_final).then_some(&mut leaves),
            )
            .unwrap_or_else(|error| (json!({"accepted":false,"error":error,"property_proved":false,"property_refuted":false}),None));
            verified_bundle = snapshot;
            return llm::session::CheckResult {
                accepted: verified_bundle.is_some(),
                feedback,
            };
        }
        check_flat_candidate(&task, checked, text, is_final, &cached_solver, &smt_dir)
    };
    let run = llm::session::run_turn_checked(
        &instructions,
        config,
        &mut check_graph_candidate,
        &std::env::current_exe().map_err(|e| e.to_string())?,
        &root.join("graph"),
        max_checks,
        llm::codex::Turn::Start,
        &read_roots,
    )?;
    if run.accepted
        && let Some(bundle) = verified_bundle
    {
        bundle
            .archive(&root.join("composition"))
            .map_err(|e| format!("cannot archive composition: {e}"))?;
    }
    Ok(run)
}

fn check_flat_candidate(
    task: &crate::verification::task::Task,
    checked: &reduction::CheckedReduction,
    text: &str,
    is_final: bool,
    cached_solver: &Portfolio,
    smt_dir: &Path,
) -> llm::session::CheckResult {
    let replay = |use_rtl_cache| {
        task.check_liveness_candidate(
            text,
            checked,
            &[],
            cached_solver,
            Some(smt_dir),
            use_rtl_cache,
        )
    };
    let result = if is_final {
        replay(false)
    } else {
        match replay(true) {
            Ok(report) if report.property_proved || report.property_refuted => replay(false),
            other => other,
        }
    };
    match result {
        Ok(report) => llm::session::CheckResult {
            accepted: report.property_proved || report.property_refuted,
            feedback: graph_feedback(json!(report)),
        },
        Err(LivenessError::Frontend(e)) => llm::session::CheckResult {
            accepted: false,
            feedback: json!({"property_proved":false,"frontend_error":true,"error":e}),
        },
        Err(LivenessError::Verification(e)) => llm::session::CheckResult {
            accepted: false,
            feedback: if e.contains("query node limit") {
                serde_json::json!({"property_proved":false,"error":e,"next_check":"The query was not built; this is neither SAT nor UNSAT. Isolate the questionable edge or obligation before extending the path."})
            } else {
                serde_json::json!({"property_proved":false,"error":e})
            },
        },
    }
}

/// Point into the actual evidence, without duplicating a model or changing the verdict.
pub(crate) fn graph_feedback(mut feedback: Value) -> Value {
    if feedback["property_proved"] == true || feedback["property_refuted"] == true {
        return feedback;
    }
    for (i, item) in feedback["obligations"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
    {
        let mut path = format!("/obligations/{i}");
        let hint = if item["kind"] == "infeasible_cycle_pair" {
            "These consecutive guards contradict the input/clock protocol. No prefix can repair this cycle."
        } else if item["kind"] == "concrete_lasso" && item["memory_limit"] == true {
            "Witness check exceeded the solver RSS memory limit. Shorten symbolic vig_prefix/vig_cycle segments, split with checkpoints, or switch to vig_prefix_trace."
        } else if item["kind"] == "concrete_lasso" && item["status"] == "Unsat" {
            "This exact prefix and repeating fair cycle have no witness. This does not exclude other routes or prove the property."
        } else if item["kind"] == "recurrent_region" || item["kind"] == "checkpointed_lasso" {
            if let Some(checks) = item["checks"].as_array()
                && !checks.is_empty()
            {
                let last = checks.len() - 1;
                path.push_str(&format!("/checks/{last}"));
                let check = &checks[last];
                if check["memory_limit"] == true {
                    "Witness check exceeded the solver RSS memory limit. Shorten symbolic vig_prefix/vig_cycle segments, add intermediate checkpoints, or switch to vig_prefix_trace."
                } else {
                    match (check["kind"].as_str(), check["status"].as_str()) {
                        (Some("prefix_entry"), Some("Unsat")) => {
                            "The initial prefix segment cannot reach its checkpoint node."
                        }
                        (Some("region_entry"), Some("Unsat")) => {
                            "The submitted prefix cannot reach this region. Closure was not checked."
                        }
                        (
                            Some(
                                "prefix_segment"
                                | "region_entry"
                                | "checkpoint_lasso"
                                | "region_without_bad_round",
                            ),
                            Some("Sat"),
                        ) => {
                            "Some checkpoint or region member has no extension along this route. Compare bad_entry_state with reached_state on prefix_entry (or the initial region_entry), when present. Tighten the checkpoint predicate or change the segment or cycle."
                        }
                        (_, Some(status)) => match status {
                            "Unknown" => {
                                "Witness check returned Unknown (solver timeout/undecided). Simplify the route, shorten the segment, or use vig_prefix_trace."
                            }
                            _ => {
                                "Witness check did not succeed; inspect its status and failed check before editing the route."
                            }
                        },
                        _ => {
                            "Witness check did not produce a definite verdict; inspect the check details."
                        }
                    }
                }
            } else {
                "A witness check is undecided. Inspect the query status before changing the route."
            }
        } else if item["outcome"] == "counterexample" {
            "Inspect this failed coverage or invariant check before arguing progress."
        } else if item["outcome"] == "empty" {
            "The proposed initial domain is empty. Check startup and coverage; no progress argument was established."
        } else if item["outcome"] == "inconclusive" && item["memory_limit"] == true {
            "Solver exceeded the RSS memory limit on this obligation. Simplify or split the invariant/lemma predicates so each step query stays compact."
        } else if item["outcome"] == "inconclusive" {
            "The checker could not decide this obligation. Inspect its solver status; no violating step was established."
        } else if item["obligation"] == "missing_rank_for_scc" {
            "This cyclic component has no applicable progress certificate."
        } else if item["proved_by"].is_null()
            && let Some((index, activation)) = item["activations"].as_array().and_then(|xs| {
                xs.iter()
                    .enumerate()
                    .find(|(_, a)| a["obligation"].is_string())
            })
        {
            path.push_str(&format!("/activations/{index}"));
            if activation["obligation"] == "activation_recurrence" {
                "Order passed. Inspect the inactive component: what forces another activation or exit?"
            } else if activation["local_step_reachability_unchecked"].is_object() {
                "Order failed locally. Trace the reported pre/post values to RTL: can that source be reached, or does it need an inductive invariant?"
            } else {
                "Order is not established. Inspect the solver status; unknown does not supply a counterexample."
            }
        } else if item["proved_by"].is_null()
            && item["local_steps_reachability_unchecked"][0].is_object()
        {
            path.push_str("/local_steps_reachability_unchecked/0");
            "Check the reported order violation against the RTL; this step alone does not establish reachability."
        } else {
            continue;
        };
        let mut focus = serde_json::json!({"evidence":path,"interpretation":hint});
        for key in ["clause", "scc", "rank", "from_edge", "to_edge", "check"] {
            if let Some(value) = feedback
                .pointer(&path)
                .and_then(|entry| entry.get(key))
                .or_else(|| item.get(key))
            {
                focus[key] = value.clone();
            }
        }
        feedback["next_check"] = focus;
        break;
    }
    feedback
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reduction_guidance_follows_the_sampling_words() {
        let mut original = Contract {
            target: "G F p".parse().unwrap(),
            assumptions: "G q".parse().unwrap(),
            clock_assumptions: vec![],
        };
        let mut context = json!({"source_conjuncts":{"target":["G F p"], "assumptions":["G q"]}});
        let rules = |contract: &Contract, context: &serde_json::Value| {
            let prompt = reduction_prompt(contract, context).unwrap();
            let (rules, data) = prompt.split_once("\n\nFixed host context:\n").unwrap();
            assert_eq!(data, context.to_string());
            [
                "`disabled_ap`",
                "`clock_assumptions`",
                "automatic grouping",
                "Spot PSL",
            ]
            .map(|s| rules.contains(s))
        };
        assert_eq!(rules(&original, &context), [false; 4]);
        original
            .clock_assumptions
            .push(crate::logic::ClockAssumption {
                clock: "clk2".into(),
                assumptions: "True".parse().unwrap(),
            });
        context["cross_clock_temporal_assumptions"] =
            json!([{"clock":"clk2", "source_conjuncts":[]}]);
        assert_eq!(rules(&original, &context), [false, true, false, false]);
        context["cross_clock_temporal_assumptions"][0] = json!({"clock":"clk2", "source_conjuncts":["{q}!"], "cancellations":[{"disabled_ap":"d"}]});
        assert_eq!(rules(&original, &context), [true; 4]);
    }
}
