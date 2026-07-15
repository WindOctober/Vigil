use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use vigil::{AnalysisArtifact, EdgeKind, TemporalExpr};

fn manifest_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn test_output_root() -> PathBuf {
    manifest_root().join("target/test-output/canonical-case")
}

fn workspace_root() -> PathBuf {
    manifest_root()
        .parent()
        .expect("Vigil has a workspace parent")
        .to_path_buf()
}

fn run_cli(output: &Path) -> Output {
    let tmp = test_output_root().join("runtime-tmp");
    fs::create_dir_all(&tmp).expect("create runtime temp directory");
    Command::new(env!("CARGO_BIN_EXE_vigil"))
        .current_dir(workspace_root())
        .env("TMPDIR", &tmp)
        .env("VIGIL_ROOT", manifest_root())
        .env("SLANG_ROOT", manifest_root().join("tools/slang-v11.0"))
        .args(["analyze-case", "--case-id", "LIV-000401", "--output"])
        .arg(output)
        .output()
        .expect("launch vigil CLI")
}

fn assert_cli_success(output: &Output, invocation: &str) {
    assert!(
        output.status.success(),
        "{invocation} failed ({}):\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stdout.is_empty(),
        "CLI JSON belongs only in --output"
    );
}

fn path_is(symbol_path: &str, leaf: &str) -> bool {
    symbol_path == leaf || symbol_path.ends_with(&format!(".{leaf}"))
}

#[test]
fn liv_000401_real_elaboration_semantics_proof_and_replay_are_deterministic() {
    let output_root = test_output_root();
    assert!(output_root.starts_with(manifest_root()));
    fs::create_dir_all(&output_root).expect("create test output directory");
    let first_path = output_root.join("liv-000401-a.json");
    let second_path = output_root.join("liv-000401-b.json");

    let first_run = run_cli(&first_path);
    assert_cli_success(&first_run, "first deterministic replay");
    let second_run = run_cli(&second_path);
    assert_cli_success(&second_run, "second deterministic replay");
    let first_bytes = fs::read(&first_path).expect("read first runtime artifact");
    let second_bytes = fs::read(&second_path).expect("read second runtime artifact");
    assert_eq!(
        first_bytes, second_bytes,
        "identical inputs must produce byte-identical JSON"
    );

    let text = String::from_utf8(first_bytes.clone()).expect("artifact is UTF-8 JSON");
    assert!(!text.contains("\"timestamp\""));
    assert!(!text.contains("\"created_at\""));
    assert!(
        !text.contains(&workspace_root().to_string_lossy().to_string()),
        "artifact must use stable workspace-relative source paths"
    );
    let artifact: AnalysisArtifact =
        serde_json::from_slice(&first_bytes).expect("artifact matches public schema");

    assert_eq!(artifact.schema_version, 1);
    assert_eq!(artifact.case_id, "LIV-000401");
    assert!(artifact.slang_version.starts_with("11.0"));
    assert_eq!(artifact.compile_plan.top, "prim_arbiter_tree_tb");
    assert_eq!(artifact.compile_plan.defines, ["FPV_ON"]);
    assert_eq!(
        artifact.compile_plan.parameters,
        BTreeMap::from([
            ("DW".into(), "32".into()),
            ("EnDataPort".into(), "1".into()),
            ("N".into(), "8".into()),
        ])
    );
    assert!(
        artifact
            .compile_plan
            .semantic_interface
            .contains("Vigil-owned")
    );
    assert!(
        artifact
            .compile_plan
            .semantic_interface
            .contains("not Slang AST JSON")
    );
    for required_input in [
        "prim_arbiter_tree.sv",
        "prim_arbiter_tree_tb.sv",
        "prim_assert.sv",
        "prim_assert_standard_macros.svh",
    ] {
        assert!(
            artifact
                .compile_plan
                .inputs
                .iter()
                .any(|input| input.path.ends_with(required_input) && input.sha256.len() == 64),
            "compile plan omitted {required_input}"
        );
    }
    assert!(artifact.compile_plan.normalizations.is_empty());

    assert_eq!(artifact.frontend.status, "elaborated");
    assert!(
        artifact
            .frontend
            .hierarchy
            .iter()
            .any(|node| { node.definition == "prim_arbiter_tree_tb" && node.parent.is_none() })
    );
    for (symbol_name, width) in [("req_i", 8), ("gnt_o", 8), ("prio_mask_q", 8)] {
        let symbol = artifact
            .elaborated_symbols
            .iter()
            .find(|symbol| {
                symbol.name == symbol_name || path_is(&symbol.hierarchical_name, symbol_name)
            })
            .unwrap_or_else(|| panic!("missing elaborated symbol {symbol_name}"));
        assert_eq!(symbol.ty.width, width, "{symbol:#?}");
        assert!(symbol.ty.four_state);
        assert!(symbol.location.line > 0);
    }
    assert!(artifact.frontend.procedures.iter().any(|procedure| {
        procedure
            .nonblocking_writes
            .iter()
            .any(|write| path_is(write, "prio_mask_q"))
            && procedure.events.iter().any(|event| {
                event.signal.contains("clk_i") && event.edge.to_ascii_lowercase().contains("pos")
            })
            && procedure
                .events
                .iter()
                .any(|event| event.signal.contains("rst_ni") && event.asynchronous)
    }));

    let extracted = artifact
        .frontend
        .assertions
        .iter()
        .find(|property| property.id == "NoStarvation_A")
        .expect("Slang-extracted NoStarvation_A");
    assert_eq!(extracted.clock_event, "posedge clk_i");
    assert!(extracted.disable_iff.contains("rst_ni"));
    assert!(extracted.antecedent.contains("ready_i"));
    assert!(matches!(
        &extracted.consequent,
        TemporalExpr::StrongUnboundedDelay { min: 0, max, predicate }
            if max == "unbounded" && predicate == "gnt_o[k]"
    ));
    let target = &artifact.target_property;
    assert_eq!(target.id, "NoStarvation_A");
    assert_eq!(target.role, "assert");
    assert_eq!(target.clock_event, "posedge clk_i");
    assert_eq!(target.implication, "|->");
    assert!(
        target
            .operator_facts
            .iter()
            .any(|fact| fact == "binary:OverlappedImplication")
    );
    assert!(target.sampling.contains("Preponed"));
    assert!(target.sampling.contains("Observed"));
    assert!(target.disable_iff.contains("rst_ni"));
    assert!(target.macro_origin.contains("ASSERT"));
    assert!(matches!(
        &target.consequent,
        TemporalExpr::StrongUnboundedDelay { min: 0, max, predicate }
            if max == "unbounded" && predicate == "gnt_o[k]"
    ));

    let assumptions: BTreeMap<_, _> = artifact
        .verification_context
        .assumptions
        .iter()
        .map(|assumption| (assumption.id.as_str(), assumption))
        .collect();
    for required in [
        "KStable_M",
        "KRange_M",
        "ReadyIsStable_M",
        "ReqsAreStable_M",
        "ReadyStable_M",
        "ReqsStable_M",
    ] {
        assert!(
            assumptions.contains_key(required),
            "missing assumption {required}"
        );
    }
    assert_eq!(assumptions["KRange_M"].class, "sampled_state_constraint");
    assert!(!assumptions["KRange_M"].invariant_eligible);
    assert!(
        artifact
            .verification_context
            .initial_assumption_ids
            .is_empty()
    );
    assert_eq!(
        artifact.verification_context.sampled_state_assumption_ids,
        vec!["KRange_M".to_string()]
    );
    for temporal_step in [
        "KStable_M",
        "ReadyIsStable_M",
        "ReqsAreStable_M",
        "ReadyStable_M",
        "ReqsStable_M",
    ] {
        assert!(!assumptions[temporal_step].invariant_eligible);
    }
    assert_eq!(artifact.verification_context.temporal_fairness.len(), 1);
    assert_eq!(
        artifact.verification_context.temporal_fairness[0].id,
        "clock-progress.clk_i"
    );
    assert!(!artifact.verification_context.temporal_fairness[0].invariant_eligible);
    assert!(
        artifact
            .verification_context
            .clock_progress
            .contains("stopped-clock")
    );
    assert!(
        artifact
            .verification_context
            .disable_iff_policy
            .contains("never inserted into environment constraints")
    );
    assert!(
        artifact
            .verification_context
            .reset_semantics
            .contains("no reset occurrence is assumed")
    );
    assert!(
        artifact
            .verification_context
            .assumptions
            .iter()
            .all(|assumption| !assumption.normalized.contains("disable iff"))
    );

    let domain = artifact
        .clock_domains
        .iter()
        .find(|domain| domain.id == "domain.clk_i.posedge")
        .expect("canonical clock domain");
    assert_eq!(domain.clock, "clk_i");
    assert_eq!(domain.owned_state, ["prio_mask_q"]);
    assert_eq!(domain.asynchronous_reset_events, ["event.rst_ni.negedge"]);
    assert!(domain.non_triggered_semantics.contains("hold"));
    assert!(
        artifact
            .transition_system
            .events
            .iter()
            .any(|event| { event.id == "event.rst_ni.negedge" && event.asynchronous })
    );
    assert!(artifact.transition_system.updates.iter().any(|update| {
        update.target == "prio_mask_q"
            && update.event == "event.rst_ni.negedge"
            && update.value == "8'h00"
            && update.priority == 0
    }));
    assert!(artifact.transition_system.updates.iter().any(|update| {
        update.target == "prio_mask_q"
            && update.event == "event.clk_i.posedge"
            && update.assignment_semantics.contains("old current-state")
            && update.guard == "rst_ni"
            && update.priority == 1
    }));
    assert!(artifact.transition_system.updates.iter().any(|update| {
        update.target == "prio_mask_q"
            && update.event == "event.clk_i.posedge"
            && update.guard == "!rst_ni"
            && update.value == "8'h00"
    }));

    let edge_kinds: Vec<_> = artifact
        .dependency_graph
        .edges
        .iter()
        .map(|edge| edge.kind.clone())
        .collect();
    for required_kind in [
        EdgeKind::Data,
        EdgeKind::Control,
        EdgeKind::Reset,
        EdgeKind::Index,
        EdgeKind::Clock,
        EdgeKind::SameStep,
        EdgeKind::NextStep,
    ] {
        assert!(
            edge_kinds.iter().any(|kind| kind == &required_kind),
            "canonical graph omitted typed edge {required_kind:?}"
        );
    }
    let alias_path = |compact: &str| {
        artifact
            .dependency_graph
            .edges
            .iter()
            .find(|edge| {
                edge.to_name == compact
                    && edge.step_relation == "canonical_alias_equivalence"
                    && edge.from_name.contains('.')
            })
            .map(|edge| edge.from_name.clone())
            .unwrap_or_else(|| panic!("missing exact alias binding for {compact}"))
    };
    let req = alias_path("req_i");
    let mask = alias_path("prio_mask_q");
    let grant = alias_path("gnt_o");
    for (from, to, scheduling_kind) in [
        (&req, &mask, EdgeKind::NextStep),
        (&mask, &mask, EdgeKind::NextStep),
        (&mask, &grant, EdgeKind::SameStep),
    ] {
        assert!(artifact.dependency_graph.edges.iter().any(|edge| {
            edge.from_name.as_str() == from.as_str()
                && edge.to_name.as_str() == to.as_str()
                && edge.kind == EdgeKind::Data
                && edge.step_relation.contains("summary")
                && edge.conservative
                && edge.guard.is_none()
        }));
        assert!(artifact.dependency_graph.edges.iter().any(|edge| {
            edge.from_name.as_str() == from.as_str()
                && edge.to_name.as_str() == to.as_str()
                && edge.kind == scheduling_kind
                && edge.step_relation.contains("summary")
                && edge.conservative
                && edge.guard.is_none()
        }));
    }
    for retained in ["gnt_o", "req_i", "ready_i", "rst_ni", "k", "prio_mask_q"] {
        assert!(artifact.slice.retained.iter().any(|name| name == retained));
        assert!(
            artifact
                .slice
                .retained
                .iter()
                .any(|name| name == &alias_path(retained))
        );
    }
    for excluded in ["data_i", "data_o", "gnt_cnt"] {
        let paths = artifact
            .elaborated_symbols
            .iter()
            .filter(|symbol| symbol.name == excluded)
            .map(|symbol| &symbol.hierarchical_name)
            .collect::<Vec<_>>();
        assert!(!paths.is_empty(), "missing elaborated exclusion {excluded}");
        for path in paths {
            assert!(artifact.slice.excluded.contains(path));
            assert!(artifact.slice.exclusion_reasons.contains_key(path));
        }
    }
    assert_eq!(
        artifact.slice.policy,
        "conservative_reverse_reachability_over_all_typed_edges"
    );

    assert_eq!(artifact.automaton.proof.status, "verified");
    assert!(artifact.automaton.proof.concrete_transition_authoritative);
    let obligation_status: BTreeMap<_, _> = artifact
        .automaton
        .proof
        .obligations
        .iter()
        .map(|obligation| (obligation.id.as_str(), obligation.status.as_str()))
        .collect();
    for required in [
        "automaton.coverage",
        "automaton.closure",
        "automaton.goal",
        "ranking.lower_bound",
        "ranking.decrease",
        "clock.progress.path_premise.binding",
        "property.trigger.disable_preemption",
        "transition.source_equivalence",
        "transition.smt_definition_equivalence",
    ] {
        assert_eq!(obligation_status.get(required), Some(&"proved"));
    }
    let source_equivalence = artifact
        .automaton
        .proof
        .obligations
        .iter()
        .find(|obligation| obligation.id == "transition.source_equivalence")
        .expect("source-derived equivalence obligation");
    assert_eq!(source_equivalence.kind, "slang_driver_equation_equivalence");
    assert!(source_equivalence.evidence.contains("83 continuous facts"));
    assert!(source_equivalence.evidence.contains("binding SHA-256"));
    let smt_equivalence = artifact
        .automaton
        .proof
        .obligations
        .iter()
        .find(|obligation| obligation.id == "transition.smt_definition_equivalence")
        .expect("serialized SMT definition equivalence obligation");
    assert_eq!(smt_equivalence.kind, "serialized_smt_ground_equivalence");
    assert!(smt_equivalence.evidence.contains("65536 mask/request"));
    assert!(smt_equivalence.evidence.contains("1048576 indexed gnt-k"));
    assert!(
        smt_equivalence
            .evidence
            .contains("exact SMT prelude SHA-256")
    );
    assert!(
        smt_equivalence
            .binding
            .property_elements
            .iter()
            .any(|item| item
                .strip_prefix("source_evaluator_binding:")
                .is_some_and(
                    |hash| hash.len() == 64 && hash.bytes().all(|byte| byte.is_ascii_hexdigit())
                ))
    );
    assert!(
        smt_equivalence
            .binding
            .property_elements
            .iter()
            .any(|item| item
                .strip_prefix("canonical_smt_prelude_sha256:")
                .is_some_and(
                    |hash| hash.len() == 64 && hash.bytes().all(|byte| byte.is_ascii_hexdigit())
                ))
    );
    assert_eq!(
        artifact
            .transition_system
            .source_binding
            .combinational_fact_ids
            .len(),
        83
    );
    assert!(
        artifact
            .transition_system
            .source_binding
            .validation
            .contains("vigil.slang-driver-evaluator.v1")
    );
    assert_eq!(artifact.automaton.ranking, artifact.ranking);
    assert!(!artifact.support_boundary.is_empty());
}
