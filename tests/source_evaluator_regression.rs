use std::sync::OnceLock;

use vigil::BitRange;
use vigil::proof::{
    canonical_smt_prelude_text, exhaustive_smt_definition_equivalence,
    exhaustive_smt_definition_equivalence_with_prelude, exhaustive_source_equivalence,
    symbolic_smt_wrapper_equivalence_with_prelude,
};
use vigil::source_evaluator::CanonicalSourceEvaluator;

fn canonical_frontend() -> vigil::FrontendIr {
    static FRONTEND: OnceLock<vigil::FrontendIr> = OnceLock::new();
    FRONTEND
        .get_or_init(|| {
            vigil::analyze_liv_000401()
                .expect("fresh canonical analysis")
                .frontend
        })
        .clone()
}

#[test]
fn exact_slang_driver_facts_compile_and_match_every_compact_transition() {
    let evaluator = CanonicalSourceEvaluator::compile(&canonical_frontend())
        .expect("compile exact Slang driver facts");
    assert_eq!(evaluator.continuous_fact_ids().len(), 83);
    assert_eq!(evaluator.state_fact_ids().len(), 2);
    assert_eq!(evaluator.equation_count(), 85);
    assert_eq!(evaluator.binding_sha256().len(), 64);
    assert_eq!(
        exhaustive_source_equivalence(&evaluator).expect("source equivalence"),
        262_144
    );
}

#[test]
fn semantic_rhs_change_is_executed_and_rejected_even_when_fact_topology_is_unchanged() {
    let frontend = canonical_frontend();
    let original = CanonicalSourceEvaluator::compile(&frontend).expect("original evaluator");
    let mut changed = frontend;
    let driver = changed
        .drivers
        .iter_mut()
        .find(|driver| {
            driver.kind == "continuous"
                && driver.lhs == "gnt_o[offset]"
                && driver.value == "req_i[offset] & sel_tree[Pa] & ready_i"
        })
        .expect("one source grant fact");
    driver.value = "req_i[offset] & sel_tree[Pa] | ready_i".into();

    let changed = CanonicalSourceEvaluator::compile(&changed)
        .expect("changed expression remains in the supported evaluator grammar");
    assert_ne!(original.binding_sha256(), changed.binding_sha256());
    let counterexample =
        exhaustive_source_equivalence(&changed).expect_err("semantic mutation must fail");
    assert!(counterexample.values.contains_key("slang_driver_evaluator"));
    assert_eq!(
        counterexample.values["source_evaluator_binding_sha256"],
        changed.binding_sha256()
    );
}

#[test]
fn source_evaluator_reference_roles_are_exact_and_not_union_laundered() {
    fn grant_driver(frontend: &mut vigil::FrontendIr) -> &mut vigil::DriverIr {
        frontend
            .drivers
            .iter_mut()
            .find(|driver| {
                driver.kind == "continuous"
                    && driver.lhs == "gnt_o[offset]"
                    && driver.value == "req_i[offset] & sel_tree[Pa] & ready_i"
            })
            .expect("canonical grant source fact")
    }

    let baseline = canonical_frontend();
    CanonicalSourceEvaluator::compile(&baseline).expect("canonical role binding");

    let mut rhs_to_index = baseline.clone();
    let driver = grant_driver(&mut rhs_to_index);
    let ready_position = driver
        .rhs_symbols
        .iter()
        .position(|path| path.ends_with(".ready_i"))
        .expect("ready_i RHS role");
    let ready = driver.rhs_symbols.remove(ready_position);
    driver.index_symbols.push(ready);
    driver.index_symbols.sort();
    let error = CanonicalSourceEvaluator::compile(&rhs_to_index)
        .expect_err("moving an RHS reference into the index set must fail");
    assert!(error.contains("RHS reference-role mismatch"), "{error}");

    let mut control_to_index = baseline.clone();
    let reset_driver = control_to_index
        .drivers
        .iter_mut()
        .find(|driver| {
            driver.kind == "nonblocking"
                && driver.target.ends_with(".prio_mask_q")
                && driver.value == "'0"
        })
        .expect("canonical reset state fact");
    let reset = reset_driver
        .control_symbols
        .pop()
        .expect("reset control role");
    reset_driver.index_symbols.push(reset);
    reset_driver.index_symbols.sort();
    let error = CanonicalSourceEvaluator::compile(&control_to_index)
        .expect_err("moving a control reference into the index set must fail");
    assert!(error.contains("control reference-role mismatch"), "{error}");

    let mut missing_index = baseline;
    let driver = grant_driver(&mut missing_index);
    let pa_position = driver
        .index_symbols
        .iter()
        .position(|path| path.ends_with(".Pa"))
        .expect("Pa index role");
    let pa = driver.index_symbols.remove(pa_position);
    assert!(
        driver.rhs_symbols.contains(&pa),
        "Pa must remain available through the union to exercise the old bypass"
    );
    let error = CanonicalSourceEvaluator::compile(&missing_index)
        .expect_err("an index reference retained only as RHS must fail");
    assert!(error.contains("index reference-role mismatch"), "{error}");
}

#[test]
fn source_evaluator_role_sets_are_canonical_and_allow_legitimate_overlap() {
    fn grant_driver(frontend: &mut vigil::FrontendIr) -> &mut vigil::DriverIr {
        frontend
            .drivers
            .iter_mut()
            .find(|driver| {
                driver.kind == "continuous"
                    && driver.lhs == "gnt_o[offset]"
                    && driver
                        .value
                        .starts_with("req_i[offset] & sel_tree[Pa] & ready_i")
            })
            .expect("canonical grant source fact")
    }

    let baseline = canonical_frontend();
    let grant = baseline
        .drivers
        .iter()
        .find(|driver| {
            driver.kind == "continuous"
                && driver.lhs == "gnt_o[offset]"
                && driver.value == "req_i[offset] & sel_tree[Pa] & ready_i"
        })
        .expect("canonical grant source fact");
    for suffix in [".offset", ".Pa"] {
        let path = grant
            .index_symbols
            .iter()
            .find(|path| path.ends_with(suffix))
            .expect("canonical index path");
        assert!(
            grant.rhs_symbols.contains(path),
            "an index selector is also an RHS value reference"
        );
    }
    for update in baseline
        .drivers
        .iter()
        .filter(|driver| driver.kind == "nonblocking" && driver.target.ends_with(".prio_mask_q"))
    {
        assert!(
            update.rhs_symbols.contains(&update.target),
            "guarded NBA must retain the old destination dependency"
        );
    }
    CanonicalSourceEvaluator::compile(&baseline)
        .expect("cross-role overlap and synthetic NBA retention are valid");

    let mut repeated_occurrence = baseline.clone();
    grant_driver(&mut repeated_occurrence).value =
        "req_i[offset] & sel_tree[Pa] & ready_i & ready_i".into();
    CanonicalSourceEvaluator::compile(&repeated_occurrence)
        .expect("repeated textual occurrences share one semantic role-set member");

    let mut duplicate_entry = baseline.clone();
    let driver = grant_driver(&mut duplicate_entry);
    let ready = driver
        .rhs_symbols
        .iter()
        .find(|path| path.ends_with(".ready_i"))
        .cloned()
        .expect("ready_i RHS role");
    driver.rhs_symbols.push(ready);
    driver.rhs_symbols.sort();
    let error = CanonicalSourceEvaluator::compile(&duplicate_entry)
        .expect_err("duplicate serialized role entries must fail");
    assert!(error.contains("strictly sorted, unique"), "{error}");

    let mut reordered = baseline;
    let driver = grant_driver(&mut reordered);
    driver.rhs_symbols.swap(0, 1);
    let error = CanonicalSourceEvaluator::compile(&reordered)
        .expect_err("noncanonical serialized role order must fail");
    assert!(error.contains("strictly sorted, unique"), "{error}");
}

#[test]
fn unsupported_expression_or_missing_cell_fails_closed_before_proof() {
    let mut unsupported = canonical_frontend();
    unsupported
        .drivers
        .iter_mut()
        .find(|driver| driver.location.line == 148 && driver.kind == "continuous")
        .expect("tree select equation")
        .value = "req_tree[C0] + req_tree[C1]".into();
    assert!(CanonicalSourceEvaluator::compile(&unsupported).is_err());

    let mut missing = canonical_frontend();
    let index = missing
        .drivers
        .iter()
        .position(|driver| {
            driver.kind == "continuous"
                && driver.lhs == "gnt_o[offset]"
                && driver.location.line == 126
        })
        .expect("grant equation");
    missing.drivers.remove(index);
    assert!(CanonicalSourceEvaluator::compile(&missing).is_err());
}

#[test]
fn integral_witness_is_required_for_executed_symbols_and_rhs_expressions() {
    let baseline = canonical_frontend();
    assert!(
        baseline.symbols.iter().any(|symbol| {
            !symbol.ty.integral
                && !symbol.ty.unpacked_dimensions.is_empty()
                && symbol.hierarchical_name.ends_with(".data_i")
        }),
        "the canonical frontend must retain its excluded structural data-port container"
    );
    CanonicalSourceEvaluator::compile(&baseline)
        .expect("an unrelated structural container is not executed as an integral value");

    let mut changed_symbol = baseline.clone();
    let request_type = &mut changed_symbol
        .symbols
        .iter_mut()
        .find(|symbol| {
            symbol
                .hierarchical_name
                .ends_with(".i_prim_arbiter_tree.req_i")
        })
        .expect("canonical request symbol")
        .ty;
    let original_width = request_type.width;
    let original_ranges = request_type.packed_ranges.clone();
    request_type.integral = false;
    assert_eq!(request_type.width, original_width);
    assert_eq!(request_type.packed_ranges, original_ranges);
    let error = CanonicalSourceEvaluator::compile(&changed_symbol)
        .expect_err("unchanged width metadata cannot substitute for the integral witness");
    assert!(error.contains("non-integral type"), "{error}");

    let mut changed_rhs = baseline;
    let driver = changed_rhs
        .drivers
        .iter_mut()
        .find(|driver| {
            driver.kind == "continuous"
                && driver.lhs == "gnt_o[offset]"
                && driver.value == "req_i[offset] & sel_tree[Pa] & ready_i"
        })
        .expect("canonical grant source fact");
    let rhs_type = driver.rhs_type.as_mut().expect("Slang-resolved RHS type");
    let original_width = rhs_type.width;
    let original_ranges = rhs_type.packed_ranges.clone();
    rhs_type.integral = false;
    assert_eq!(rhs_type.width, original_width);
    assert_eq!(rhs_type.packed_ranges, original_ranges);
    let error = CanonicalSourceEvaluator::compile(&changed_rhs)
        .expect_err("an executed expression needs its own integral type witness");
    assert!(error.contains("RHS has non-integral type"), "{error}");
}

#[test]
fn executed_type_contract_rejects_nonfixed_and_inconsistent_width_metadata() {
    fn request_type(frontend: &mut vigil::FrontendIr) -> &mut vigil::TypeIr {
        &mut frontend
            .symbols
            .iter_mut()
            .find(|symbol| {
                symbol
                    .hierarchical_name
                    .ends_with(".i_prim_arbiter_tree.req_i")
            })
            .expect("canonical request symbol")
            .ty
    }
    fn state_rhs_type(frontend: &mut vigil::FrontendIr) -> &mut vigil::TypeIr {
        frontend
            .drivers
            .iter_mut()
            .find(|driver| {
                driver.kind == "nonblocking"
                    && driver.target.ends_with(".prio_mask_q")
                    && driver.value == "prio_mask_d"
            })
            .expect("canonical normal state update")
            .rhs_type
            .as_mut()
            .expect("Slang-resolved state RHS type")
    }

    let baseline = canonical_frontend();

    let mut qualified_builtin = baseline.clone();
    let builtin = &mut qualified_builtin
        .symbols
        .iter_mut()
        .find(|symbol| {
            symbol.constant_value.is_some()
                && symbol.hierarchical_name.ends_with(".gen_level[0].C0")
                && symbol.ty.kind == "int"
        })
        .expect("used canonical int constant")
        .ty;
    builtin.kind = "int unsigned".into();
    builtin.signed = false;
    CanonicalSourceEvaluator::compile(&qualified_builtin)
        .expect("signedness-qualified builtin atom uses its first kind token and exact width");

    let mut zero_width = baseline.clone();
    request_type(&mut zero_width).width = 0;
    let error = CanonicalSourceEvaluator::compile(&zero_width)
        .expect_err("zero-width executed symbol must fail closed");
    assert!(error.contains("zero-width"), "{error}");

    let mut unpacked = baseline.clone();
    request_type(&mut unpacked)
        .unpacked_dimensions
        .push(BitRange {
            left: 0,
            right: 1,
            width: 2,
            direction: "upto".into(),
        });
    let error = CanonicalSourceEvaluator::compile(&unpacked)
        .expect_err("an unpacked container must not be executed as a packed vector");
    assert!(error.contains("structural container"), "{error}");

    let mut inconsistent = baseline.clone();
    request_type(&mut inconsistent).packed_ranges[0].width = 7;
    let error = CanonicalSourceEvaluator::compile(&inconsistent)
        .expect_err("packed bounds and exported range width must agree");
    assert!(error.contains("bounds [7:0] require 8"), "{error}");

    let mut zero_width_rhs = baseline.clone();
    state_rhs_type(&mut zero_width_rhs).width = 0;
    let error = CanonicalSourceEvaluator::compile(&zero_width_rhs)
        .expect_err("zero-width executed expression must fail closed");
    assert!(error.contains("zero-width"), "{error}");

    let mut unpacked_rhs = baseline.clone();
    state_rhs_type(&mut unpacked_rhs)
        .unpacked_dimensions
        .push(BitRange {
            left: 0,
            right: 1,
            width: 2,
            direction: "upto".into(),
        });
    let error = CanonicalSourceEvaluator::compile(&unpacked_rhs)
        .expect_err("an unpacked expression type must fail closed");
    assert!(error.contains("structural container"), "{error}");

    let mut inconsistent_rhs = baseline.clone();
    state_rhs_type(&mut inconsistent_rhs).packed_ranges[0].width = 7;
    let error = CanonicalSourceEvaluator::compile(&inconsistent_rhs)
        .expect_err("expression packed bounds and exported range width must agree");
    assert!(error.contains("bounds [7:0] require 8"), "{error}");

    let mut missing_packed_rhs = baseline.clone();
    state_rhs_type(&mut missing_packed_rhs)
        .packed_ranges
        .clear();
    let error = CanonicalSourceEvaluator::compile(&missing_packed_rhs)
        .expect_err("a vector expression cannot lose its authoritative packed range");
    assert!(
        error.contains("without an explicit Slang packed range"),
        "{error}"
    );

    let mut wrong_context_width_rhs = baseline.clone();
    let rhs_type = state_rhs_type(&mut wrong_context_width_rhs);
    rhs_type.width = 4;
    rhs_type.packed_ranges = vec![BitRange {
        left: 3,
        right: 0,
        width: 4,
        direction: "downto".into(),
    }];
    let error = CanonicalSourceEvaluator::compile(&wrong_context_width_rhs)
        .expect_err("an internally consistent RHS type must still match assignment context");
    assert!(error.contains("executed destination width 8"), "{error}");

    let mut missing_rhs_type = baseline;
    missing_rhs_type
        .drivers
        .iter_mut()
        .find(|driver| {
            driver.kind == "continuous"
                && driver.lhs == "gnt_o[offset]"
                && driver.value == "req_i[offset] & sel_tree[Pa] & ready_i"
        })
        .expect("canonical grant source fact")
        .rhs_type = None;
    let error = CanonicalSourceEvaluator::compile(&missing_rhs_type)
        .expect_err("missing expression type must fail before evaluation");
    assert!(error.contains("no Slang-resolved RHS type"), "{error}");
}

#[test]
fn actual_smt_definitions_are_exhaustively_bound_and_semantic_drift_is_rejected() {
    let evaluator = CanonicalSourceEvaluator::compile(&canonical_frontend())
        .expect("compile exact Slang driver facts");
    let checked = exhaustive_smt_definition_equivalence(&evaluator)
        .expect("actual canonical SMT prelude must match the source-equivalent Rust model");
    assert_eq!(checked.mask_request_batches, 65_536);
    assert_eq!(checked.winner_contexts, 65_280);
    assert_eq!(checked.next_mask_contexts, 262_144);
    assert_eq!(checked.grant_index_contexts, 1_048_576);
    assert_eq!(checked.ranking_contexts, 262_144);
    assert_eq!(checked.bit_selection_contexts, 524_288);
    assert_eq!(checked.valid_mask_contexts, 65_536);
    assert_eq!(checked.liveness_bound_contexts, 524_288);
    assert_eq!(checked.event_wrapper_contexts, 10);
    assert_eq!(checked.sampled_successor_contexts, 524_288);
    assert_eq!(checked.assumption_activation_contexts, 9);
    assert_eq!(checked.symbolic_wrapper_contracts, 18);
    assert_eq!(
        checked.source_evaluator_binding_sha256,
        evaluator.binding_sha256()
    );
    assert_eq!(checked.ground_query_sha256.len(), 64);

    let original = canonical_smt_prelude_text();
    let changed = original.replacen(
        "(ite (= ((_ extract 0 0) (priority r m)) #b1) #b000",
        "(ite (= ((_ extract 0 0) (priority r m)) #b1) #b001",
        1,
    );
    assert_ne!(
        changed, original,
        "mutation must alter the actual winner definition"
    );
    let counterexample = exhaustive_smt_definition_equivalence_with_prelude(&evaluator, &changed)
        .expect_err("SMT winner drift must fail the independent ground cross-check");
    assert!(
        counterexample
            .values
            .get("failed_ground_check")
            .is_some_and(|value| value == "winner")
            || counterexample
                .values
                .get("failed_symbolic_wrapper_contract")
                .is_some_and(|value| value == "wins-within-eight.source-bound"),
        "winner drift escaped named source-to-SMT contracts: {counterexample:#?}"
    );
    assert_ne!(
        counterexample.values["smt_prelude_sha256"],
        checked.prelude_sha256
    );
    assert_eq!(
        counterexample.values["source_evaluator_binding_sha256"],
        evaluator.binding_sha256()
    );
}

#[test]
fn live_smt_wrappers_are_symbolically_bound_and_mutations_fail_fast() {
    let evaluator = CanonicalSourceEvaluator::compile(&canonical_frontend())
        .expect("compile exact Slang driver facts");
    let original = canonical_smt_prelude_text();
    assert_eq!(
        symbolic_smt_wrapper_equivalence_with_prelude(&evaluator, &original).unwrap(),
        18
    );

    let mutations = [
        (
            "disable_event.wrapper",
            "(define-fun disable_event () Bool (event-disable reset_n_observed async_reset_event))",
            "(define-fun disable_event () Bool (event-disable reset_n async_reset_event))",
        ),
        (
            "transition_relation_alt.wrapper",
            "(define-fun transition_relation_alt () Bool\n  (sampled-transition-holds mask mask_next_alt req ready reset_n_observed",
            "(define-fun transition_relation_alt () Bool\n  (sampled-transition-holds mask mask_next req ready reset_n_observed",
        ),
        (
            "step-assumptions-fn.helper",
            "(and (= nxt-k cur-k)",
            "(and (= cur-req #xa5) (= nxt-k cur-k)",
        ),
        (
            "protocol_assumptions.wrapper",
            "(protocol-assumptions-fn mask req req_next k ready reset_n req_chk))",
            "(protocol-assumptions-fn mask req req_next k ready reset_n true))",
        ),
        (
            "source_step_assumptions.wrapper",
            "(and step_assumptions protocol_assumptions))",
            "step_assumptions)",
        ),
    ];
    for (expected_contract, from, to) in mutations {
        assert!(original.contains(from), "missing mutation anchor {from:?}");
        let changed = original.replacen(from, to, 1);
        let counterexample =
            match symbolic_smt_wrapper_equivalence_with_prelude(&evaluator, &changed) {
                Ok(_) => panic!("accepted {expected_contract} mutation"),
                Err(counterexample) => counterexample,
            };
        assert_eq!(
            counterexample.values["failed_symbolic_wrapper_contract"],
            expected_contract
        );
    }
}

#[test]
fn every_live_property_helper_has_an_independent_full_domain_contract() {
    let evaluator = CanonicalSourceEvaluator::compile(&canonical_frontend())
        .expect("compile exact Slang driver facts");
    let original = canonical_smt_prelude_text();
    let mutations = [
        (
            "bit-at.source-index",
            "(ite (= i #x00000000) (= ((_ extract 0 0) v) #b1)",
            "(ite (= i #x00000000) false",
        ),
        (
            "valid-mask.source-shape",
            "(define-fun valid-mask ((m (_ BitVec 8))) Bool (or ",
            "(define-fun valid-mask ((m (_ BitVec 8))) Bool (or true ",
        ),
        (
            "wins-within-eight.source-bound",
            "(and (k-in-range i) (bit-at r i)",
            "(and (k-in-range i) true",
        ),
    ];
    for (expected_contract, from, to) in mutations {
        assert!(original.contains(from), "missing mutation anchor {from:?}");
        let changed = original.replacen(from, to, 1);
        let counterexample =
            exhaustive_smt_definition_equivalence_with_prelude(&evaluator, &changed)
                .expect_err("a live helper weakening must fail source-to-SMT binding");
        assert_eq!(
            counterexample.values["failed_symbolic_wrapper_contract"],
            expected_contract
        );
    }
}

#[test]
fn numeric_vector_binding_rejects_ascending_nonzero_and_multidimensional_ranges() {
    fn request_type(frontend: &mut vigil::FrontendIr) -> &mut vigil::TypeIr {
        &mut frontend
            .symbols
            .iter_mut()
            .find(|symbol| {
                symbol
                    .hierarchical_name
                    .ends_with(".i_prim_arbiter_tree.req_i")
            })
            .expect("canonical request symbol")
            .ty
    }

    let baseline = canonical_frontend();
    CanonicalSourceEvaluator::compile(&baseline).expect("baseline descending ranges");

    let mut ascending = baseline.clone();
    request_type(&mut ascending).packed_ranges = vec![BitRange {
        left: 0,
        right: 7,
        width: 8,
        direction: "upto".into(),
    }];
    let error = CanonicalSourceEvaluator::compile(&ascending)
        .expect_err("ascending numeric mapping must fail closed");
    assert!(error.contains("zero-based descending"), "{error}");

    let mut nonzero = baseline.clone();
    request_type(&mut nonzero).packed_ranges = vec![BitRange {
        left: 15,
        right: 8,
        width: 8,
        direction: "downto".into(),
    }];
    assert!(CanonicalSourceEvaluator::compile(&nonzero).is_err());

    let mut multidimensional = baseline.clone();
    request_type(&mut multidimensional)
        .packed_ranges
        .push(BitRange {
            left: 1,
            right: 0,
            width: 2,
            direction: "downto".into(),
        });
    assert!(CanonicalSourceEvaluator::compile(&multidimensional).is_err());

    let mut unpacked = baseline;
    request_type(&mut unpacked)
        .unpacked_dimensions
        .push(BitRange {
            left: 1,
            right: 0,
            width: 2,
            direction: "downto".into(),
        });
    assert!(CanonicalSourceEvaluator::compile(&unpacked).is_err());
}
