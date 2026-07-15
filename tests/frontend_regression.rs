use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use vigil::dependency::GraphBuilder;
use vigil::ffi::{self, AssignmentFact, CompileRequest, FrontendResult};
use vigil::frontend::{compile_liv_000401, convert_frontend_result};
use vigil::ir::{EdgeKind, TemporalExpr};

fn manifest_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn fixture_path(name: &str) -> PathBuf {
    manifest_root()
        .join("tests/fixtures")
        .join(format!("{name}.sv"))
}

fn compile_fixture(name: &str) -> FrontendResult {
    let source = fixture_path(name);
    assert!(source.is_file(), "missing fixture {}", source.display());
    let request = CompileRequest::new(
        vec![source.to_string_lossy().into_owned()],
        vec![name.to_string()],
    );
    ffi::compile(&request).unwrap_or_else(|error| panic!("facade failed for {name}: {error}"))
}

fn diagnostic_summary(result: &FrontendResult) -> String {
    result
        .diagnostics
        .iter()
        .map(|diagnostic| {
            format!(
                "{} {} at {}:{}:{}: {}",
                diagnostic.severity,
                diagnostic.code,
                diagnostic.location.file,
                diagnostic.location.start_line,
                diagnostic.location.start_column,
                diagnostic.message
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn assert_supported(result: &FrontendResult, fixture: &str) {
    assert!(
        result.ok,
        "Slang did not accept {fixture}:\n{}",
        diagnostic_summary(result)
    );
    assert!(
        result.complete,
        "semantic extraction for {fixture} was incomplete: {:#?}",
        result.unsupported
    );
    assert!(
        result.slang_version.starts_with("11.0"),
        "fixture was not elaborated by pinned Slang v11: {}",
        result.slang_version
    );
    assert_eq!(result.schema_version, "vigil.frontend.v0.1");
}

fn path_is(symbol_path: &str, leaf: &str) -> bool {
    symbol_path == leaf || symbol_path.ends_with(&format!(".{leaf}"))
}

fn assignments_to<'a>(result: &'a FrontendResult, leaf: &str) -> Vec<&'a AssignmentFact> {
    result
        .assignments
        .iter()
        .filter(|assignment| {
            assignment
                .lhs_symbols
                .iter()
                .any(|symbol| path_is(symbol, leaf))
        })
        .collect()
}

fn edge_is(edge: &str, expected: &str) -> bool {
    edge.replace('_', "").eq_ignore_ascii_case(expected)
}

#[test]
fn all_supported_semantic_fixtures_elaborate_completely() {
    for fixture in [
        "assertion_semantics",
        "assertion_defaults",
        "always_star_blocking",
        "always_star_complete_guarded",
        "always_star_not_time_zero",
        "always_comb_whole_before_dynamic",
        "asynchronous_reset",
        "blocking_order",
        "combinational_dependencies",
        "compilation_unit_import_supported",
        "conditional_hold",
        "control_dependencies",
        "frontend_semantic_edges",
        "fixed_array_structural_uses",
        "index_and_ranges",
        "last_assignment_priority",
        "net_declaration_assignment_supported",
        "nba_old_state",
        "two_clock_smoke",
    ] {
        let result = compile_fixture(fixture);
        assert_supported(&result, fixture);
        assert!(
            result
                .hierarchy
                .iter()
                .any(|node| node.definition == fixture),
            "Slang did not elaborate top {fixture}"
        );
        assert!(
            result
                .symbols
                .iter()
                .all(|symbol| symbol.location.start_line > 0),
            "{fixture} contains a symbol without a source location"
        );
    }
}

#[test]
fn typed_symbols_and_source_ranges_survive_the_facade() {
    let result = compile_fixture("index_and_ranges");
    assert_supported(&result, "index_and_ranges");

    let word = result
        .symbols
        .iter()
        .find(|symbol| path_is(&symbol.path, "word_i"))
        .expect("word_i symbol");
    assert_eq!(word.bit_width, 32);
    assert!(word.is_integral);
    assert!(word.is_four_state);
    assert!(!word.is_signed);
    assert!(
        word.type_text.replace(' ', "").contains("[31:0]"),
        "packed range was lost from type text: {}",
        word.type_text
    );
    assert!(word.direction.to_ascii_lowercase().contains("in"));
    assert_eq!(word.packed_ranges.len(), 1);
    assert_eq!(word.packed_ranges[0].left, 31);
    assert_eq!(word.packed_ranges[0].right, 0);
    assert!(word.location.file.ends_with("index_and_ranges.sv"));

    let fixed = assignments_to(&result, "fixed_range_o");
    assert_eq!(fixed.len(), 1, "fixed range driver: {fixed:#?}");
    assert!(
        fixed[0].rhs_text.replace(' ', "").contains("[15:8]"),
        "fixed part select was not preserved: {}",
        fixed[0].rhs_text
    );

    let indexed = assignments_to(&result, "indexed_range_o");
    assert_eq!(indexed.len(), 1, "indexed range driver: {indexed:#?}");
    assert!(indexed[0].rhs_text.contains("base_i"));
    assert!(indexed[0].rhs_text.contains('4'));
}

#[test]
fn assignment_rhs_type_is_slang_resolved_not_text_inferred() {
    let result = compile_fixture("frontend_semantic_edges");
    assert_supported(&result, "frontend_semantic_edges");
    let assignment = result
        .assignments
        .iter()
        .find(|assignment| {
            assignment
                .lhs_symbols
                .iter()
                .any(|symbol| path_is(symbol, "signed_o"))
        })
        .expect("signed RHS assignment");
    assert_eq!(assignment.rhs_text, "signed_i");
    assert!(assignment.rhs_is_integral);
    assert!(assignment.rhs_is_signed);
    assert!(assignment.rhs_is_four_state);
    assert_eq!(assignment.rhs_bit_width, 4);
    assert_eq!(assignment.rhs_packed_ranges.len(), 1);
    assert_eq!(assignment.rhs_packed_ranges[0].left, 3);
    assert_eq!(assignment.rhs_packed_ranges[0].right, 0);

    let ir = convert_frontend_result(result, &manifest_root()).unwrap();
    let rhs_type = ir
        .drivers
        .iter()
        .find(|driver| path_is(&driver.target, "signed_o"))
        .and_then(|driver| driver.rhs_type.as_ref())
        .expect("stable DriverIr RHS type");
    assert_eq!(rhs_type.width, 4);
    assert!(rhs_type.signed);
    assert!(rhs_type.four_state);
}

#[test]
fn facade_exports_clock_reset_read_write_control_and_index_facts() {
    let reset = compile_fixture("asynchronous_reset");
    assert_supported(&reset, "asynchronous_reset");
    let sequential = reset
        .procedures
        .iter()
        .find(|procedure| {
            procedure
                .events
                .iter()
                .any(|event| edge_is(&event.edge, "posedge"))
        })
        .expect("always_ff procedure");
    assert_eq!(sequential.events.len(), 2, "{sequential:#?}");
    let clock = sequential
        .events
        .iter()
        .find(|event| edge_is(&event.edge, "posedge"))
        .expect("posedge clock event");
    assert!(path_is(&clock.signal_paths[0], "clk_i"));
    assert!(!clock.asynchronous);
    assert_eq!(clock.classification, "clock");
    let asynchronous_reset = sequential
        .events
        .iter()
        .find(|event| edge_is(&event.edge, "negedge"))
        .expect("negedge reset event");
    assert!(path_is(&asynchronous_reset.signal_paths[0], "rst_ni"));
    assert!(asynchronous_reset.asynchronous);
    assert_eq!(asynchronous_reset.classification, "asynchronous_reset");

    let state_updates = assignments_to(&reset, "state_q");
    assert_eq!(state_updates.len(), 2, "{state_updates:#?}");
    assert!(state_updates.iter().all(|assignment| {
        assignment.kind.to_ascii_lowercase().contains("nonblocking") && assignment.supported
    }));
    assert!(
        reset
            .read_write
            .iter()
            .any(|access| { access.access == "write" && path_is(&access.symbol_path, "state_q") })
    );
    assert!(reset.read_write.iter().any(|access| {
        access.access == "read"
            && access.role == "control"
            && path_is(&access.symbol_path, "rst_ni")
    }));

    let control = compile_fixture("control_dependencies");
    assert_supported(&control, "control_dependencies");
    let selected = assignments_to(&control, "selected_o");
    assert_eq!(selected.len(), 2, "{selected:#?}");
    assert!(selected.iter().all(|assignment| {
        assignment.control_guard.contains("select_i") && assignment.supported
    }));
    let local_initializer = control
        .assignments
        .iter()
        .find(|assignment| {
            assignment.kind == "automatic_variable_initializer_blocking"
                && assignment
                    .lhs_symbols
                    .iter()
                    .any(|symbol| path_is(symbol, "local_true"))
        })
        .expect("ordered automatic declaration initializer");
    assert!(local_initializer.supported);
    assert!(
        local_initializer
            .rhs_symbols
            .iter()
            .any(|symbol| path_is(symbol, "when_true_i"))
    );
    assert!(
        selected
            .iter()
            .any(|assignment| assignment.control_guard.contains("|(")
                && assignment.control_guard.contains("=== 1'b1"))
    );
    assert!(
        selected
            .iter()
            .any(|assignment| assignment.control_guard.contains("!== 1'b1"))
    );
    assert_eq!(
        control
            .symbols
            .iter()
            .find(|symbol| path_is(&symbol.path, "select_i"))
            .expect("multi-bit selector")
            .bit_width,
        2
    );
    assert!(selected.iter().all(|assignment| {
        assignment.control_guard.contains("|(")
            && !assignment.control_guard.contains("((select_i) ===")
    }));
    for leaf in ["select_i", "valid_i"] {
        assert!(
            control
                .read_write
                .iter()
                .any(|access| { access.role == "control" && path_is(&access.symbol_path, leaf) }),
            "missing control read for {leaf}"
        );
    }

    let indexed = compile_fixture("index_and_ranges");
    assert_supported(&indexed, "index_and_ranges");
    let selected_bit = assignments_to(&indexed, "selected_bit_o");
    assert_eq!(selected_bit.len(), 1, "{selected_bit:#?}");
    assert!(
        selected_bit[0]
            .index_symbols
            .iter()
            .any(|symbol| path_is(symbol, "bit_index_i")),
        "dynamic RHS selector must be exported as an index dependency: {:#?}",
        selected_bit[0]
    );
    let indexed_range = assignments_to(&indexed, "indexed_range_o");
    assert!(
        indexed_range[0]
            .index_symbols
            .iter()
            .any(|symbol| path_is(symbol, "base_i")),
        "indexed part-select base must be exported as an index dependency: {:#?}",
        indexed_range[0]
    );
    let bit_write = assignments_to(&indexed, "bits_q")
        .into_iter()
        .find(|assignment| assignment.lhs_text.contains("bit_index_i"))
        .expect("dynamic bit write");
    assert!(
        bit_write
            .index_symbols
            .iter()
            .any(|symbol| path_is(symbol, "bit_index_i"))
    );
    assert!(
        indexed.read_write.iter().any(|access| {
            access.role == "index" && path_is(&access.symbol_path, "bit_index_i")
        })
    );

    let comb = compile_fixture("combinational_dependencies");
    assert_supported(&comb, "combinational_dependencies");
    assert!(comb.assignments.iter().any(|assignment| {
        assignment.kind == "continuous"
            && assignment
                .lhs_symbols
                .iter()
                .any(|symbol| path_is(symbol, "sum_o"))
    }));
    assert!(comb.procedures.iter().any(|procedure| {
        procedure
            .events
            .iter()
            .any(|event| event.expression == "@*")
    }));
}

#[test]
fn assertion_sampling_disable_and_strong_unbounded_operators_are_distinct() {
    let result = compile_fixture("assertion_semantics");
    assert_supported(&result, "assertion_semantics");

    let target = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "EventuallyGrant_A")
        .expect("EventuallyGrant_A");
    assert!(target.kind.to_ascii_lowercase().contains("assert"));
    assert_eq!(target.clock_events.len(), 1);
    assert!(edge_is(&target.clock_events[0].edge, "posedge"));
    assert!(target.clock_events[0].expression.contains("clk_i"));
    assert!(target.disable_expression.contains("rst_ni"));
    assert!(target.antecedent_expression.contains("req_i"));
    assert!(target.consequent_expression.contains("strong"));
    assert!(target.consequent_expression.contains("0:$"));
    assert!(
        target
            .operator_facts
            .iter()
            .any(|operator| operator == "strong")
    );
    assert!(target.operator_facts.iter().any(|operator| {
        operator.contains("delay:0:$") || operator.contains("sequence_concat")
    }));
    assert_eq!(target.implication_operator, "|->");
    assert_eq!(target.consequent_kind, "strong_unbounded_delay");
    assert_eq!(target.consequent_delay_min, 0);
    assert_eq!(target.consequent_delay_max, "$");
    assert!(target.consequent_predicate.contains("gnt_i"));
    assert!(target.property_expression.contains("disable iff"));
    assert!(target.body_expression.contains("req_i"));

    let initial = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "InitialEnable_M")
        .expect("initial assumption");
    assert!(initial.kind.to_ascii_lowercase().contains("assume"));
    assert!(initial.clock_events.is_empty());
    assert_eq!(initial.operator_facts, ["immediate"]);

    let fairness = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "ReadyEventually_M")
        .expect("temporal fairness assumption");
    assert!(fairness.kind.to_ascii_lowercase().contains("assume"));
    assert!(
        fairness
            .operator_facts
            .iter()
            .any(|operator| operator == "strong")
    );
    assert!(fairness.consequent_expression.contains("0:$"));
    assert_ne!(fairness.operator_facts, initial.operator_facts);
}

#[test]
fn unsupported_legal_constructs_are_never_silently_accepted() {
    let result = compile_fixture("unsupported_constructs");
    assert!(
        result.ok,
        "fixture is legal SystemVerilog and should compile:\n{}",
        diagnostic_summary(&result)
    );
    assert!(
        !result.complete,
        "unsupported constructs cannot yield a complete semantic extraction"
    );
    assert!(!result.unsupported.is_empty());
    let facts = result
        .unsupported
        .iter()
        .map(|fact| {
            format!("{} {} {}", fact.category, fact.kind, fact.message).to_ascii_lowercase()
        })
        .collect::<Vec<_>>();
    assert!(
        facts.iter().any(|fact| fact.contains("latch")),
        "always_latch needs an explicit support-boundary fact: {facts:#?}"
    );
    assert!(
        facts
            .iter()
            .any(|fact| fact.contains("delay") || fact.contains("timing")),
        "delayed assignment needs an explicit support-boundary fact: {facts:#?}"
    );
    assert!(
        result
            .unsupported
            .iter()
            .all(|fact| fact.location.start_line > 0),
        "support-boundary facts require source locations"
    );
}

#[test]
fn facade_rejects_missing_sources_without_constructing_partial_semantics() {
    let request = CompileRequest::new(Vec::new(), vec!["missing".into()]);
    let result = ffi::compile(&request).expect("facade returns a structured failure");
    assert!(!result.ok);
    assert!(!result.complete);
    assert!(result.hierarchy.is_empty());
    assert!(result.symbols.is_empty());
    assert!(
        result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "vigil.frontend.no_sources")
    );
}

#[test]
fn fixture_paths_do_not_escape_the_test_tree() {
    // Keep test input resolution deterministic and independent of the invoking cwd.
    for fixture in ["nba_old_state", "two_clock_smoke"] {
        let path = fixture_path(fixture);
        assert!(path.starts_with(manifest_root().join(Path::new("tests/fixtures"))));
    }
}

#[test]
fn always_comb_read_before_later_write_fails_closed_on_preentry_state() {
    let result = compile_fixture("always_comb_read_before_write_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete, "ordered pre-entry state was accepted");
    let finding = result
        .unsupported
        .iter()
        .find(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "ordered_read_before_later_write"
        })
        .expect("explicit ordered read-before-write support boundary");
    assert!(path_is(&finding.owner, "b_o"), "{finding:#?}");
    let procedure = result
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_ordered_preentry"))
        .expect("named always_comb procedure");
    assert!(!procedure.supported, "{procedure:#?}");
    assert!(
        result
            .assignments
            .iter()
            .filter(|assignment| assignment.owner == procedure.id)
            .all(|assignment| !assignment.supported),
        "both sides of the unsupported ordering need rejected driver facts"
    );
}

#[test]
fn event_controlled_blocking_state_write_fails_closed_instead_of_becoming_same_step() {
    let result = compile_fixture("event_blocking_state_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(
        !result.complete,
        "event-controlled state write was accepted"
    );
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "assignment"
                && fact.kind == "event_controlled_blocking_state_write"
                && fact.message.contains("event fires")
        }),
        "{:#?}",
        result.unsupported
    );
    let assignment = assignments_to(&result, "value_q")
        .into_iter()
        .find(|assignment| assignment.kind == "blocking")
        .expect("blocking state assignment fact");
    assert!(!assignment.supported);
    assert!(
        result
            .procedures
            .iter()
            .find(|procedure| procedure.id == assignment.owner)
            .is_some_and(|procedure| !procedure.supported)
    );
}

#[test]
fn ref_port_aliasing_fails_closed_instead_of_becoming_a_directed_transfer() {
    let result = compile_fixture("ref_port_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(
        !result.complete,
        "ref alias was accepted as directed dataflow"
    );
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "port_connection"
                && fact.kind == "ref_alias"
                && fact.message.contains("shared object")
        }),
        "{:#?}",
        result.unsupported
    );
    assert!(result.port_connections.iter().any(|connection| {
        connection.direction.eq_ignore_ascii_case("ref") && !connection.supported
    }));
}

#[test]
fn guarded_and_partial_nbas_export_old_state_feedback_and_form_state_sccs() {
    for (fixture, state) in [
        ("conditional_hold", "value_q"),
        ("index_and_ranges", "bits_q"),
    ] {
        let raw = compile_fixture(fixture);
        assert_supported(&raw, fixture);
        let state_assignments = assignments_to(&raw, state);
        assert!(
            state_assignments.iter().any(|assignment| {
                assignment.kind == "nonblocking"
                    && assignment.control_guard != "true"
                    && assignment
                        .rhs_symbols
                        .iter()
                        .any(|symbol| path_is(symbol, state))
            }),
            "missing explicit old-state read for {fixture}.{state}: {state_assignments:#?}"
        );

        let ir = convert_frontend_result(raw, &manifest_root()).expect("converted frontend IR");
        let state_path = ir
            .procedures
            .iter()
            .flat_map(|procedure| &procedure.nonblocking_writes)
            .find(|symbol| path_is(symbol, state))
            .cloned()
            .expect("state identity");
        let mut graph = GraphBuilder::default();
        for driver in &ir.drivers {
            graph
                .add_driver_dependencies(driver)
                .expect("bounded frontend driver");
        }
        let graph = graph.finish(&BTreeSet::from([state_path.clone()]));
        for kind in [EdgeKind::Data, EdgeKind::NextStep] {
            assert!(
                graph.edges.iter().any(|edge| {
                    edge.from_name == state_path && edge.to_name == state_path && edge.kind == kind
                }),
                "missing {kind:?} old-state feedback for {fixture}.{state}"
            );
        }
        assert!(
            graph
                .state_sccs
                .iter()
                .any(|scc| { scc.members == [state_path.clone()] && scc.cyclic }),
            "old-state feedback did not form a cyclic state SCC: {:#?}",
            graph.state_sccs
        );
    }
}

#[test]
fn converted_ir_preserves_source_bound_properties_and_assumption_classes() {
    let raw = compile_fixture("assertion_semantics");
    assert_supported(&raw, "assertion_semantics");
    let ir = convert_frontend_result(raw, &manifest_root()).expect("converted frontend IR");

    let target = ir
        .assertions
        .iter()
        .find(|property| property.id == "EventuallyGrant_A")
        .expect("converted target");
    assert_eq!(target.implication, "|->");
    assert!(target.source_expression.contains("disable iff"));
    assert!(target.operator_facts.iter().any(|fact| fact == "strong"));
    match &target.consequent {
        TemporalExpr::StrongUnboundedDelay {
            min,
            max,
            predicate,
        } => {
            assert_eq!(*min, 0);
            assert_eq!(max, "unbounded");
            assert!(predicate.contains("gnt_i"));
        }
        other => panic!("wrong target lowering: {other:?}"),
    }

    let initial = ir
        .assumptions
        .iter()
        .find(|assumption| assumption.id == "InitialEnable_M")
        .expect("converted initial assumption");
    assert_eq!(initial.class, "initial_state_constraint");
    assert!(initial.clock.is_empty());
    assert!(initial.disable_condition.is_empty());
    assert_eq!(initial.normalized, "initial_enable_i");
    assert!(!initial.invariant_eligible);

    let fairness = ir
        .assumptions
        .iter()
        .find(|assumption| assumption.id == "ReadyEventually_M")
        .expect("converted fairness assumption");
    assert_eq!(fairness.class, "temporal_fairness");
    assert!(!fairness.invariant_eligible);
    assert!(fairness.source_expression.contains("strong"));
    assert!(
        fairness
            .referenced_symbols
            .iter()
            .any(|name| path_is(name, "ready_i"))
    );
    let disabled = ir
        .assumptions
        .iter()
        .find(|assumption| assumption.id == "DisabledState_M")
        .expect("disabled sampled assumption");
    assert_eq!(disabled.class, "sampled_state_constraint");
    assert!(!disabled.disable_condition.is_empty());
    assert!(!disabled.invariant_eligible);

    let ordered_raw = compile_fixture("assumption_ordering");
    assert!(ordered_raw.ok, "{}", diagnostic_summary(&ordered_raw));
    assert!(!ordered_raw.complete);
    let initial_write = assignments_to(&ordered_raw, "state_o")
        .into_iter()
        .next()
        .expect("initial design-state write");
    assert!(!initial_write.supported, "{initial_write:#?}");
    assert!(
        ordered_raw.unsupported.iter().any(|fact| {
            fact.category == "assignment" && fact.kind == "initial_procedural_write"
        })
    );
    let ordered = convert_frontend_result(ordered_raw, &manifest_root())
        .expect("unsupported ordered initial assumption evidence");
    let after_assignment = ordered
        .assumptions
        .iter()
        .find(|assumption| assumption.normalized.contains("state_o"))
        .expect("ordered immediate assumption");
    assert_eq!(after_assignment.class, "procedural_immediate_constraint");
    assert!(!after_assignment.invariant_eligible);
}

#[test]
fn unsupported_assumption_support_bit_dominates_class_and_invariant_eligibility() {
    let mut raw = compile_fixture("assertion_semantics");
    assert_supported(&raw, "assertion_semantics");
    let fact = raw
        .assertions
        .iter_mut()
        .find(|fact| fact.name == "DisabledState_M")
        .expect("sampled state assumption fact");
    fact.supported = false;
    fact.clock_events.clear();
    fact.disable_expression.clear();
    fact.disable_symbol_paths.clear();
    raw.complete = false;

    let ir = convert_frontend_result(raw, &manifest_root())
        .expect("unsupported assumption conversion boundary");
    let assumption = ir
        .assumptions
        .iter()
        .find(|assumption| assumption.id == "DisabledState_M")
        .expect("converted unsupported assumption");
    assert_eq!(assumption.class, "unsupported_constraint");
    assert!(!assumption.invariant_eligible);
}

#[test]
fn ranges_generate_scopes_ports_roles_and_event_iff_survive_conversion() {
    let raw = compile_fixture("frontend_semantic_edges");
    assert_supported(&raw, "frontend_semantic_edges");

    let ascending = raw
        .symbols
        .iter()
        .find(|symbol| path_is(&symbol.path, "ascending_i"))
        .expect("ascending_i");
    assert_eq!(ascending.packed_ranges.len(), 1);
    assert_eq!(
        (
            ascending.packed_ranges[0].left,
            ascending.packed_ranges[0].right
        ),
        (0, 3)
    );
    assert_eq!(ascending.packed_ranges[0].direction, "upto");
    let unpacked = raw
        .symbols
        .iter()
        .find(|symbol| path_is(&symbol.path, "unpacked_i"))
        .expect("unpacked_i");
    assert_eq!(unpacked.packed_ranges.len(), 1);
    assert_eq!(unpacked.unpacked_ranges.len(), 1);
    assert_eq!(
        (
            unpacked.unpacked_ranges[0].left,
            unpacked.unpacked_ranges[0].right
        ),
        (2, 5)
    );

    let generated: Vec<_> = raw
        .hierarchy
        .iter()
        .filter(|scope| scope.kind == "GenerateBlock" && scope.path.contains("gen_state"))
        .collect();
    assert_eq!(generated.len(), 2, "{generated:#?}");
    assert_ne!(generated[0].path, generated[1].path);
    assert!(generated.iter().all(|scope| {
        scope
            .parameters
            .iter()
            .any(|parameter| parameter.name == "i")
    }));

    let generated_procedures: Vec<_> = raw
        .procedures
        .iter()
        .filter(|procedure| procedure.id.ends_with(".p_state"))
        .collect();
    assert_eq!(generated_procedures.len(), 2, "{generated_procedures:#?}");
    assert_ne!(generated_procedures[0].id, generated_procedures[1].id);
    for procedure in generated_procedures {
        let reset = procedure
            .events
            .iter()
            .find(|event| edge_is(&event.edge, "negedge"))
            .expect("reset-first event");
        assert!(reset.asynchronous);
        assert_eq!(reset.classification, "asynchronous_reset");
        let clock = procedure
            .events
            .iter()
            .find(|event| edge_is(&event.edge, "posedge"))
            .expect("qualified clock event");
        assert!(!clock.asynchronous);
        assert_eq!(clock.classification, "clock");
        assert!(clock.iff_expression.contains("enable_i"));
        assert!(
            clock
                .iff_signal_paths
                .iter()
                .any(|path| path_is(path, "enable_i"))
        );
        assert!(
            raw.assignments
                .iter()
                .filter(|assignment| assignment.owner == procedure.id)
                .all(|assignment| assignment
                    .control_symbols
                    .iter()
                    .any(|path| path_is(path, "enable_i")))
        );
    }

    assert!(raw.port_connections.iter().any(|connection| {
        connection.instance_path.ends_with("u_child")
            && connection.port_path.ends_with("in_i")
            && connection.expression.contains("ascending_i[0]")
            && connection.supported
    }));
    assert!(
        !raw.hierarchy
            .iter()
            .any(|scope| scope.path.contains("gen_inactive"))
    );

    let ir = convert_frontend_result(raw, &manifest_root()).expect("converted semantic edges");
    let roles = ir
        .assertions
        .iter()
        .map(|property| property.role.as_str())
        .collect::<Vec<_>>();
    assert!(roles.contains(&"cover"), "{roles:?}");
    assert!(!roles.contains(&"restrict"), "{roles:?}");
    assert!(
        ir.assumptions
            .iter()
            .any(|assumption| assumption.id.contains("restrict")
                || assumption.normalized.contains("enable_i"))
    );
    let ascending_ir = ir
        .symbols
        .iter()
        .find(|symbol| path_is(&symbol.hierarchical_name, "ascending_i"))
        .expect("converted ascending_i");
    assert_eq!(ascending_ir.ty.packed_ranges[0].direction, "upto");
    let signed = ir
        .symbols
        .iter()
        .find(|symbol| path_is(&symbol.hierarchical_name, "signed_i"))
        .expect("signed_i");
    assert!(signed.ty.signed);
    assert!(ir.port_connections.iter().any(|connection| {
        connection.instance.ends_with("u_child") && connection.port.ends_with("in_i")
    }));
    assert!(ir.drivers.iter().all(|driver| {
        !driver.source_fact_id.is_empty()
            && !driver.lhs.is_empty()
            && !driver.lhs_symbols.is_empty()
            && driver.supported
    }));
}

#[test]
fn side_effects_and_delayed_continuous_assignments_fail_closed() {
    let result = compile_fixture("unsupported_side_effects");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let kinds = result
        .unsupported
        .iter()
        .map(|fact| format!("{}::{}", fact.category, fact.kind).to_ascii_lowercase())
        .collect::<Vec<_>>();
    assert!(
        kinds.iter().any(|kind| kind.contains("continuous_delay")),
        "{kinds:?}"
    );
    assert!(
        kinds.iter().any(|kind| kind.contains("subroutine_call")),
        "{kinds:?}"
    );
    assert!(
        kinds.iter().any(|kind| kind.contains("increment")),
        "{kinds:?}"
    );
    assert!(
        kinds.iter().any(|kind| kind.contains("nested_assignment")),
        "{kinds:?}"
    );
    assert!(
        kinds.iter().any(|kind| kind.contains("static_lifetime")),
        "{kinds:?}"
    );
}

#[test]
fn stateful_system_function_fails_closed_without_rejecting_sampled_stable_property() {
    let result = compile_fixture("stateful_system_function_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "expression_side_effect"
            && fact.kind == "stateful_or_unmodeled_system_function"
    }));
    let random = assignments_to(&result, "random_o");
    assert_eq!(random.len(), 1, "{random:#?}");
    assert!(!random[0].supported);

    let stable = result
        .assertions
        .iter()
        .find(|fact| fact.name == "Stable_A")
        .expect("sampled stable property");
    assert!(stable.supported, "{stable:#?}");
    assert!(stable.body_expression.contains("$stable"));
    let random_property = result
        .assertions
        .iter()
        .find(|fact| fact.name == "RandomPredicate_A")
        .expect("stateful property predicate");
    assert!(!random_property.supported, "{random_property:#?}");
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "assertion" && fact.kind == "concurrent_property_side_effect"
    }));
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "assertion_disable" && fact.kind == "default_disable_side_effect"
    }));
}

#[test]
fn procedural_sampled_value_calls_fail_closed_but_property_sampling_remains_supported() {
    let result = compile_fixture("procedural_sampled_value_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);

    let sampled_facts = result
        .unsupported
        .iter()
        .filter(|fact| fact.kind == "procedural_sampled_value_function")
        .collect::<Vec<_>>();
    assert!(
        sampled_facts.len() >= 7,
        "all six procedural RHS calls and the guard must fail closed: {:#?}",
        result.unsupported
    );
    let sampled_assignments = assignments_to(&result, "sampled_o");
    assert_eq!(sampled_assignments.len(), 6, "{sampled_assignments:#?}");
    assert!(
        sampled_assignments.iter().all(|fact| !fact.supported),
        "procedural sampled values crossed AssignmentFact as supported"
    );
    let guarded = assignments_to(&result, "guarded_o");
    assert_eq!(guarded.len(), 2, "{guarded:#?}");
    assert!(guarded.iter().all(|fact| {
        !fact.supported
            && fact
                .control_guard
                .contains("unsupported(predicate_side_effect)")
    }));

    let property = result
        .assertions
        .iter()
        .find(|fact| fact.name == "StableProperty_A")
        .expect("sampled concurrent property");
    assert!(property.supported, "{property:#?}");
    assert!(property.body_expression.contains("$stable"));
    assert_eq!(property.clock_events.len(), 1);
}

#[test]
fn unordered_initial_processes_prevent_initial_state_assumption_strengthening() {
    let result = compile_fixture("cross_initial_assumption_race");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(
        !result.complete,
        "unordered initial-process assumption crossed the complete boundary"
    );
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "RacyEntry_M")
        .expect("position-zero immediate assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact == "initial_entry_ineligible:multiple_initial_processes")
    );
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "assumption_scheduling"
                && fact.kind == "cross_initial_process_order"
                && fact.owner == assumption.path
        }),
        "{:#?}",
        result.unsupported
    );

    let ir = convert_frontend_result(result, &manifest_root()).expect("converted race fixture");
    let assumption = ir
        .assumptions
        .iter()
        .find(|assumption| assumption.id == "RacyEntry_M")
        .expect("converted procedural assumption");
    assert_eq!(assumption.class, "unsupported_constraint");
    assert!(!assumption.invariant_eligible);
}

#[test]
fn default_assertion_controls_are_resolved_from_slang_scope() {
    let result = compile_fixture("assertion_defaults");
    assert_supported(&result, "assertion_defaults");
    let property = result
        .assertions
        .iter()
        .find(|fact| fact.name == "DefaultControls_A")
        .expect("default-controlled assertion");
    assert_eq!(property.clock_events.len(), 1, "{property:#?}");
    assert!(edge_is(&property.clock_events[0].edge, "posedge"));
    assert!(property.clock_events[0].expression.contains("clk_i"));
    assert!(property.disable_expression.contains("rst_ni"));
    assert!(
        property
            .disable_symbol_paths
            .iter()
            .any(|path| path_is(path, "rst_ni")),
        "default disable lacks a Slang-bound reset identity: {property:#?}"
    );
    assert!(
        property
            .referenced_symbols
            .iter()
            .any(|path| path_is(path, "rst_ni"))
    );
    assert!(
        property
            .clock_events
            .iter()
            .any(|event| event.classification.contains("default")
                || event.classification.contains("property"))
    );

    let ir = convert_frontend_result(result, &manifest_root()).expect("default-control IR");
    let property = ir
        .assertions
        .iter()
        .find(|property| property.id == "DefaultControls_A")
        .expect("converted default-controlled assertion");
    assert!(
        property
            .referenced_symbols
            .iter()
            .any(|path| path_is(path, "rst_ni")),
        "default disable identity did not reach stable PropertyIr / COI roots"
    );
}

#[test]
fn overlapping_partial_net_and_net_event_boundaries_fail_closed() {
    let result = compile_fixture("net_event_boundaries_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let matching = |category: &str, kind: &str| {
        result
            .unsupported
            .iter()
            .filter(|fact| fact.category == category && fact.kind == kind)
            .count()
    };
    assert_eq!(
        matching("net_semantics", "multiple_drivers"),
        1,
        "{:#?}",
        result.unsupported
    );
    assert!(
        result
            .unsupported
            .iter()
            .any(|fact| { fact.kind == "multiple_drivers" && path_is(&fact.owner, "overlap_w") }),
        "overlapping non-identical partial ValuePaths were accepted"
    );
    assert!(
        !result
            .unsupported
            .iter()
            .any(|fact| { fact.kind == "multiple_drivers" && path_is(&fact.owner, "disjoint_w") }),
        "disjoint partial ValuePaths were spuriously treated as overlapping"
    );
    assert!(
        matching("net_semantics", "delay_or_strength") >= 3,
        "net delay, charge strength, and declaration drive strength need direct facts: {:#?}",
        result.unsupported
    );
    assert!(
        matching("assignment", "continuous_drive_strength") >= 1,
        "{:#?}",
        result.unsupported
    );
    assert!(
        matching("event_control", "iff_side_effect") >= 1,
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn referenced_compilation_unit_declaration_is_bounded_but_cannot_cross_complete_boundary() {
    let result = compile_fixture("unit_reference_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete, "$unit declaration was marked complete");
    assert!(
        result
            .symbols
            .iter()
            .any(|symbol| path_is(&symbol.path, "UNIT_P")),
        "$unit parameter evidence was not retained: {:#?}",
        result.symbols
    );
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "scope"
                && fact.kind == "compilation_unit_declaration"
                && path_is(&fact.owner, "UNIT_P")
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn unreferenced_compilation_unit_initializer_side_effect_fails_closed() {
    let result = compile_fixture("compilation_unit_declaration_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(
        !result.complete,
        "an unreferenced $unit initializer side effect crossed complete=true"
    );
    assert!(
        result
            .hierarchy
            .iter()
            .any(|node| { node.definition == "compilation_unit_declaration_unsupported" })
    );

    for declaration in [
        "initialize_q",
        "unused_unit_value",
        "unit_value_without_initializer",
    ] {
        assert!(
            result.unsupported.iter().any(|fact| {
                fact.category == "scope"
                    && fact.kind == "compilation_unit_declaration"
                    && path_is(&fact.owner, declaration)
            }),
            "missing fail-closed $unit fact for {declaration}: {:#?}",
            result.unsupported
        );
    }
    assert!(
        !result.unsupported.iter().any(|fact| {
            fact.category == "scope"
                && fact.kind == "compilation_unit_declaration"
                && fact.owner == "compilation_unit_declaration_unsupported"
        }),
        "the elaborated module definition was traversed as a $unit declaration"
    );
    for declaration in ["unused_unit_value", "unit_value_without_initializer"] {
        assert!(
            result
                .symbols
                .iter()
                .any(|symbol| path_is(&symbol.path, declaration)),
            "missing bounded symbol evidence for {declaration}"
        );
    }
    let initializer = assignments_to(&result, "unused_unit_value")
        .into_iter()
        .next()
        .expect("$unit static initializer evidence");
    assert_eq!(
        initializer.kind,
        "static_variable_initializer_pre_process_scheduling_unknown"
    );
    assert!(!initializer.supported);
    assert!(
        assignments_to(&result, "q").is_empty(),
        "hidden function effects must not be invented as direct assignment facts"
    );
}

#[test]
fn resolved_compilation_unit_imports_and_empty_members_remain_complete() {
    let result = compile_fixture("compilation_unit_import_supported");
    assert_supported(&result, "compilation_unit_import_supported");
    assert!(
        !result.unsupported.iter().any(|fact| {
            fact.category == "scope" && fact.kind == "compilation_unit_declaration"
        })
    );
}

#[test]
fn distinct_compilation_units_do_not_export_colliding_unit_symbol_identities() {
    let source_a = fixture_path("compilation_unit_duplicate_a");
    let source_b = fixture_path("compilation_unit_duplicate_b");
    let request = CompileRequest::new(
        vec![
            source_a.to_string_lossy().into_owned(),
            source_b.to_string_lossy().into_owned(),
        ],
        vec![
            "compilation_unit_duplicate_a".into(),
            "compilation_unit_duplicate_b".into(),
        ],
    );
    assert!(!request.single_compilation_unit);
    let result = ffi::compile(&request).expect("multi-unit facade invocation");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(
        !result.complete,
        "two rejected $unit declarations were accepted"
    );
    let rejected_owners = result
        .unsupported
        .iter()
        .filter(|fact| {
            fact.category == "scope"
                && fact.kind == "compilation_unit_declaration"
                && fact.owner.ends_with("::duplicate_unit_value")
        })
        .map(|fact| fact.owner.as_str())
        .collect::<BTreeSet<_>>();
    assert_eq!(
        rejected_owners,
        BTreeSet::from([
            "$unit[0]::duplicate_unit_value",
            "$unit[1]::duplicate_unit_value",
        ]),
        "{:#?}",
        result.unsupported
    );
    assert!(
        !result
            .symbols
            .iter()
            .any(|symbol| path_is(&symbol.path, "duplicate_unit_value")),
        "the v0.1 path model cannot distinguish these declarations: {:#?}",
        result.symbols
    );
    assert!(
        assignments_to(&result, "duplicate_unit_value").is_empty(),
        "ambiguous $unit initialization evidence must not be exported"
    );
}

#[test]
fn assertion_clock_unit_reference_cannot_escape_declaration_closure() {
    let result = compile_fixture("assertion_clock_unit_reference_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let property = result.assertions.first().expect("default-clocked property");
    assert_eq!(property.clock_events.len(), 1, "{property:#?}");
    assert!(
        property.clock_events[0]
            .signal_paths
            .iter()
            .any(|path| path_is(path, "unit_clock"))
    );
    assert!(
        property.clock_events[0]
            .iff_signal_paths
            .iter()
            .any(|path| path_is(path, "unit_enable"))
    );
    for missing in ["unit_clock", "unit_enable"] {
        assert!(
            result.unsupported.iter().any(|fact| {
                fact.category == "scope"
                    && fact.kind == "compilation_unit_declaration"
                    && path_is(&fact.owner, missing)
            }),
            "missing assertion-clock closure fact for {missing}: {:#?}",
            result.unsupported
        );
    }
}

#[test]
fn rust_conversion_rejects_a_claimed_complete_result_with_a_dangling_reference() {
    let mut raw = compile_fixture("assertion_defaults");
    assert!(raw.complete);
    raw.assertions[0]
        .referenced_symbols
        .push("assertion_defaults.omitted_unit_value".into());
    let error = convert_frontend_result(raw, &manifest_root())
        .expect_err("complete=true cannot contain a dangling semantic reference");
    assert!(
        error.contains("without stable SymbolIr identities"),
        "{error}"
    );
}

#[test]
fn rust_conversion_checks_assertion_clock_reference_closure() {
    let mut raw = compile_fixture("assertion_defaults");
    assert!(raw.complete);
    raw.assertions[0].clock_events[0]
        .signal_paths
        .push("assertion_defaults.omitted_unit_clock".into());
    raw.assertions[0].clock_events[0]
        .iff_signal_paths
        .push("assertion_defaults.omitted_unit_clock_enable".into());
    let error = convert_frontend_result(raw, &manifest_root())
        .expect_err("complete=true cannot contain a dangling assertion clock reference");
    assert!(
        error.contains("omitted_unit_clock")
            && error.contains("omitted_unit_clock_enable")
            && error.contains("without stable SymbolIr identities"),
        "{error}"
    );
}

#[test]
fn converted_fatal_diagnostic_has_fatal_disposition() {
    let mut raw = compile_fixture("assertion_defaults");
    raw.ok = false;
    raw.complete = false;
    raw.diagnostics.push(ffi::DiagnosticFact {
        severity: "Fatal".into(),
        code: "vigil.test.fatal".into(),
        message: "synthetic fatal conversion boundary".into(),
        location: ffi::SourceLocation {
            file: fixture_path("assertion_defaults")
                .to_string_lossy()
                .into_owned(),
            start_line: 1,
            start_column: 1,
            end_line: 1,
            end_column: 1,
        },
        is_note: false,
    });
    let ir = convert_frontend_result(raw, &manifest_root()).expect("fatal diagnostic conversion");
    let diagnostic = ir
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code == "vigil.test.fatal")
        .expect("converted fatal diagnostic");
    assert_eq!(diagnostic.severity, "Fatal");
    assert_eq!(diagnostic.disposition, "fatal");
}

#[test]
fn contextual_procedural_assertion_clock_is_bound() {
    let result = compile_fixture("assertion_contextual_clock");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let property = result
        .assertions
        .first()
        .expect("context-clocked assertion");
    assert_eq!(property.clock_events.len(), 1, "{property:#?}");
    assert!(
        property.clock_events[0]
            .classification
            .contains("contextual")
    );
    assert!(property.clock_events[0].expression.contains("clk_i"));
    assert!(!property.supported, "{property:#?}");
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "assertion_scheduling" && fact.kind == "procedural_concurrent_assertion"
    }));
}

#[test]
fn guarded_procedural_concurrent_assumption_retains_inputs_but_fails_closed() {
    let result = compile_fixture("procedural_concurrent_assumption_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.kind.to_ascii_lowercase().contains("assume"))
        .expect("procedural concurrent assumption fact");
    assert!(!assumption.supported, "{assumption:#?}");
    for expected in ["enable_i", "data_i"] {
        assert!(
            assumption
                .referenced_symbols
                .iter()
                .any(|path| path_is(path, expected)),
            "missing {expected}: {assumption:#?}"
        );
    }
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact.starts_with("procedural_activation_guard:"))
    );
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "assertion_scheduling" && fact.kind == "procedural_concurrent_assertion"
    }));
    assert!(
        result
            .procedures
            .iter()
            .all(|procedure| !procedure.supported)
    );
}

#[test]
fn expect_blocking_and_following_execution_fail_closed() {
    let result = compile_fixture("expect_blocking_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let expect = result
        .assertions
        .iter()
        .find(|fact| fact.kind.eq_ignore_ascii_case("expect"))
        .expect("expect property fact");
    assert!(!expect.supported, "{expect:#?}");
    assert_eq!(expect.clock_events.len(), 1, "{expect:#?}");
    let following = assignments_to(&result, "done_o")
        .into_iter()
        .next()
        .expect("assignment following expect");
    assert!(!following.supported, "{following:#?}");
    for kind in ["expect_blocking", "after_blocking_expect"] {
        assert!(
            result.unsupported.iter().any(|fact| fact.kind == kind),
            "missing {kind}: {:#?}",
            result.unsupported
        );
    }
}

#[test]
fn final_procedure_assignments_and_assertions_are_nonexecuting_evidence() {
    let result = compile_fixture("final_procedure_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let procedure = result.procedures.first().expect("final procedure");
    assert_eq!(procedure.kind, "final");
    assert!(!procedure.supported, "{procedure:#?}");
    let assignment = assignments_to(&result, "q_o")
        .into_iter()
        .next()
        .expect("final assignment fact");
    assert!(!assignment.supported, "{assignment:#?}");
    assert!(result.assertions.iter().all(|fact| !fact.supported));
    for (category, kind) in [
        ("procedure", "final_procedure"),
        ("assignment", "final_procedure_assignment"),
        ("assertion_scheduling", "final_procedure_assertion"),
    ] {
        assert!(
            result
                .unsupported
                .iter()
                .any(|fact| fact.category == category && fact.kind == kind),
            "missing {category}::{kind}: {:#?}",
            result.unsupported
        );
    }
}

#[test]
fn deferred_and_final_immediate_assertion_regions_fail_closed() {
    let result = compile_fixture("deferred_final_immediate_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert_eq!(result.assertions.len(), 2, "{:#?}", result.assertions);
    assert!(result.assertions.iter().all(|fact| !fact.supported));
    for kind in ["deferred_immediate", "final_immediate"] {
        assert!(
            result
                .unsupported
                .iter()
                .any(|fact| { fact.category == "assertion_scheduling" && fact.kind == kind }),
            "missing assertion_scheduling::{kind}: {:#?}",
            result.unsupported
        );
    }
}

#[test]
fn specify_module_path_timing_is_an_explicit_support_boundary() {
    let result = compile_fixture("specify_timing_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    for kind in ["specify_block", "module_path_delay"] {
        assert!(
            result
                .unsupported
                .iter()
                .any(|fact| { fact.category == "timing_semantics" && fact.kind == kind }),
            "missing timing_semantics::{kind}: {:#?}",
            result.unsupported
        );
    }
}

#[test]
fn primitive_alias_resolved_net_package_and_dynamic_type_fail_closed() {
    let result = compile_fixture("unsupported_frontend_boundaries");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let facts = result
        .unsupported
        .iter()
        .map(|fact| format!("{}::{}", fact.category, fact.kind).to_ascii_lowercase())
        .collect::<Vec<_>>();
    for expected in [
        "primitive_instance",
        "net_alias",
        "resolved_or_special_net",
        "queue",
        "package",
    ] {
        assert!(
            facts.iter().any(|fact| fact.contains(expected)),
            "missing {expected}: {facts:#?}"
        );
    }
}

#[test]
fn asynchronous_data_load_is_not_misclassified_as_reset() {
    let result = compile_fixture("asynchronous_load_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let procedure = result
        .procedures
        .iter()
        .find(|p| p.events.len() == 2)
        .unwrap();
    let load = procedure
        .events
        .iter()
        .find(|event| event.expression.contains("load_i"))
        .unwrap();
    assert!(!load.asynchronous);
    assert_eq!(load.classification, "asynchronous_control_unsupported");
}

#[test]
fn races_latches_cycles_and_asynchronous_sets_fail_closed() {
    let result = compile_fixture("frontend_fail_closed_semantics");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);

    let kinds = result
        .unsupported
        .iter()
        .map(|fact| format!("{}::{}", fact.category, fact.kind))
        .collect::<Vec<_>>();
    for expected in [
        "driver_semantics::multiple_procedural_writers",
        "procedure::incomplete_always_comb_assignment",
        "combinational_semantics::combinational_cycle",
        "event_control::asynchronous_constant_set_or_control",
    ] {
        assert!(
            kinds.iter().any(|kind| kind == expected),
            "missing {expected}: {kinds:#?}"
        );
    }
    assert!(result.unsupported.iter().any(|fact| {
        fact.kind == "combinational_cycle" && path_is(&fact.owner, "hier_cycle_a")
    }));

    let set_event = result
        .procedures
        .iter()
        .flat_map(|procedure| &procedure.events)
        .find(|event| event.expression.contains("set_i"))
        .expect("asynchronous set event");
    assert!(!set_event.asynchronous);
    assert_eq!(
        set_event.classification,
        "asynchronous_constant_set_or_control_unsupported"
    );
    assert_ne!(set_event.classification, "asynchronous_reset");
}

#[test]
fn assertion_actions_fail_closed_and_nonlowered_temporal_operands_are_preserved() {
    let actions = compile_fixture("assertion_actions_unsupported");
    assert!(actions.ok, "{}", diagnostic_summary(&actions));
    assert!(!actions.complete);
    assert!(
        actions
            .unsupported
            .iter()
            .any(|fact| fact.category == "assertion_action")
    );
    assert!(
        actions.assertions[0]
            .operator_facts
            .iter()
            .any(|fact| fact.contains("action_policy"))
    );

    let temporal = compile_fixture("temporal_forms_preserved");
    assert_supported(&temporal, "temporal_forms_preserved");
    let abort = temporal
        .assertions
        .iter()
        .find(|a| a.name == "Abort_A")
        .unwrap();
    assert!(abort.body_expression.contains("accept_on"));
    assert!(abort.body_expression.contains("abort_i"));
    let case = temporal
        .assertions
        .iter()
        .find(|a| a.name == "Case_A")
        .unwrap();
    assert!(case.body_expression.contains("select_i"));
    assert!(case.body_expression.contains("2'b00"));
    assert!(case.body_expression.contains("default"));
    let ir = convert_frontend_result(temporal, &manifest_root()).unwrap();
    assert!(ir.assertions.iter().all(|property| {
        matches!(
            property.consequent,
            TemporalExpr::UnsupportedConservative { .. }
        ) && property.lowering_support == "conservative_only_temporal_form"
    }));
}

#[test]
fn malformed_source_propagates_slang_diagnostics() {
    let result = compile_fixture("malformed_frontend");
    assert!(!result.ok);
    assert!(!result.complete);
    assert!(
        result.diagnostics.iter().any(|diagnostic| {
            diagnostic.severity.eq_ignore_ascii_case("error") && diagnostic.location.start_line > 0
        }),
        "{}",
        diagnostic_summary(&result)
    );
}

#[test]
fn canonical_vendored_source_and_target_are_bound_to_the_upstream_blob() {
    let prepared = compile_liv_000401().expect("hash-guarded canonical frontend");
    let integrity = &prepared.source_integrity;
    assert_eq!(
        integrity.working_tree_sha256,
        "1c882b2439f50110e74919824b840281f514d60d60a1ea3680c20e0573c4b69d"
    );
    assert_eq!(
        integrity.upstream_git_revision,
        "a78922f14a8cc20c7ee569f322a04626f2ac6127"
    );
    assert_eq!(
        integrity.upstream_git_path,
        "hw/ip/prim/rtl/prim_arbiter_tree.sv"
    );
    assert_eq!(
        integrity.upstream_git_blob_sha256,
        "1c882b2439f50110e74919824b840281f514d60d60a1ea3680c20e0573c4b69d"
    );
    assert_eq!(
        integrity.analyzed_sha256,
        integrity.upstream_git_blob_sha256
    );
    assert!(
        integrity
            .provenance
            .contains("712eb8bfb6485cb4a237369fee588df5dd14fb1d")
    );
    assert!(integrity.provenance.contains("byte-identical"));
    assert!(integrity.provenance.contains("source-locked revision"));
    assert!(prepared.compile_plan.normalizations.is_empty());
    for authority in [
        "case.json",
        "prim_arbiter_tree_fpv.core",
        "prim_assert_sec_cm.svh",
        "prim_flop_macros.sv",
        "jaspergold/fpv.tcl",
        "vcformal/fpv.tcl",
        "sources.lock.json",
    ] {
        assert!(
            prepared
                .compile_plan
                .inputs
                .iter()
                .any(|input| input.path.ends_with(authority) && input.sha256.len() == 64)
        );
    }

    let target = prepared
        .frontend
        .assertions
        .iter()
        .find(|property| property.id == "NoStarvation_A")
        .expect("canonical Slang-bound target");
    assert!(!prepared.frontend.complete);
    assert!(prepared.frontend.target_lowering_complete);
    assert!(
        prepared
            .frontend
            .unsupported
            .iter()
            .all(|fact| fact.construct.starts_with("assertion_action::"))
    );
    assert_eq!(target.implication, "|->");
    assert!(target.antecedent.contains("ready_i"));
    assert!(target.operator_facts.iter().any(|fact| fact == "strong"));
    assert!(matches!(
        &target.consequent,
        TemporalExpr::StrongUnboundedDelay { min: 0, max, predicate }
            if max == "unbounded" && predicate == "gnt_o[k]"
    ));
}

#[test]
fn repeated_lvalue_paths_within_one_continuous_fact_fail_closed() {
    let result = compile_fixture("same_fact_net_overlap_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete, "same-fact net drivers were deduplicated");
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "net_semantics"
                && fact.kind == "multiple_drivers"
                && path_is(&fact.owner, "conflict_o")
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn repeated_output_port_lvalue_occurrences_fail_closed() {
    let result = compile_fixture("output_port_repeated_lvalue_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete, "output-port lvalue occurrences collapsed");
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "net_semantics"
                && fact.kind == "multiple_drivers"
                && path_is(&fact.owner, "conflict_o")
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn initial_assumption_follows_transitive_port_and_continuous_time_zero_writers() {
    let result = compile_fixture("initial_transitive_time_zero_race_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "p_initial_assumption" || fact.name == "Entry_M")
        .expect("initial immediate assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact == "initial_entry_ineligible:time_zero_writer_race"),
        "{assumption:#?}"
    );
}

#[test]
fn standalone_timing_controlled_immediate_assumption_fails_closed() {
    let result = compile_fixture("timing_controlled_immediate_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "p_delayed_assumption" || fact.name == "Delayed_M")
        .expect("timing-controlled immediate assumption");
    assert!(!assumption.initial_entry_eligible);
    assert!(!assumption.supported);
    let assertion = result
        .assertions
        .iter()
        .find(|fact| fact.kind.to_ascii_lowercase().contains("assert"))
        .expect("timing-controlled immediate assertion");
    assert!(!assertion.supported);
    assert!(
        result
            .unsupported
            .iter()
            .filter(|fact| {
                fact.category == "assertion_scheduling"
                    && fact.kind == "timing_controlled_immediate"
            })
            .count()
            >= 2,
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn guarded_immediate_assumption_fails_closed_when_guard_ir_is_absent() {
    let result = compile_fixture("guarded_immediate_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "p_guarded_assumption" || fact.name == "Guarded_M")
        .expect("guarded immediate assumption");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(
        assumption
            .referenced_symbols
            .iter()
            .any(|path| path_is(path, "gate_i")),
        "{assumption:#?}"
    );
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "assertion_scheduling" && fact.kind == "enclosing_procedural_guard"
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn selected_immediate_read_before_later_write_is_region_aware() {
    let result = compile_fixture("selected_immediate_read_before_write_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "immediate_assertion_read_before_later_write"
                && path_is(&fact.owner, "observed_o")
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn ordinary_always_star_blocking_equations_remain_supported() {
    let result = compile_fixture("always_star_blocking");
    assert_supported(&result, "always_star_blocking");
    let assignment = assignments_to(&result, "result_o")
        .into_iter()
        .next()
        .expect("always @* assignment");
    assert_eq!(assignment.kind, "blocking");
    assert!(assignment.supported, "{assignment:#?}");
    assert!(
        !result
            .unsupported
            .iter()
            .any(|fact| { fact.kind == "event_controlled_blocking_state_write" }),
        "{:#?}",
        result.unsupported
    );

    let guarded = compile_fixture("always_star_complete_guarded");
    assert_supported(&guarded, "always_star_complete_guarded");
    for target in ["selected_o", "defaulted_o", "indexed_o"] {
        assert!(
            assignments_to(&guarded, target)
                .iter()
                .all(|assignment| assignment.supported),
            "{target}: {:#?}",
            guarded.assignments
        );
    }
}

#[test]
fn incomplete_and_retaining_combinational_lvalues_fail_closed() {
    let incomplete = compile_fixture("always_star_incomplete_unsupported");
    assert!(incomplete.ok, "{}", diagnostic_summary(&incomplete));
    assert!(!incomplete.complete);
    assert!(incomplete.unsupported.iter().any(|fact| {
        fact.category == "combinational_semantics"
            && fact.kind == "incomplete_always_star_assignment"
    }));
    assert!(
        incomplete
            .procedures
            .iter()
            .all(|procedure| !procedure.supported)
    );
    assert!(
        assignments_to(&incomplete, "q_o")
            .iter()
            .all(|assignment| !assignment.supported)
    );

    for fixture in [
        "always_star_static_partial_unsupported",
        "always_star_dynamic_lvalue_unsupported",
        "always_comb_dynamic_lvalue_unsupported",
    ] {
        let selected = compile_fixture(fixture);
        assert!(selected.ok, "{fixture}: {}", diagnostic_summary(&selected));
        assert!(!selected.complete, "{fixture}");
        assert!(selected.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "partial_lvalue_without_whole_default"
        }));
        assert!(
            assignments_to(&selected, "q_o")
                .iter()
                .all(|assignment| !assignment.supported),
            "{fixture}: {:#?}",
            selected.assignments
        );
        assert!(
            selected
                .procedures
                .iter()
                .all(|procedure| !procedure.supported),
            "{fixture}: {:#?}",
            selected.procedures
        );
    }

    let defaulted = compile_fixture("always_comb_whole_before_dynamic");
    assert_supported(&defaulted, "always_comb_whole_before_dynamic");
    assert!(
        assignments_to(&defaulted, "q_o")
            .iter()
            .all(|assignment| assignment.supported)
    );
}

#[test]
fn ordinary_always_star_is_not_seeded_as_a_time_zero_process() {
    let result = compile_fixture("always_star_not_time_zero");
    assert_supported(&result, "always_star_not_time_zero");
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.kind.to_ascii_lowercase().contains("assume"))
        .expect("initial assumption");
    assert!(assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(assumption.supported, "{assumption:#?}");
    assert!(!result.unsupported.iter().any(|fact| {
        fact.category == "assumption_scheduling" && fact.kind == "cross_initial_process_order"
    }));
}

#[test]
fn real_time_zero_sensitivity_event_triggers_ordinary_always_star_race() {
    let result = compile_fixture("initial_triggered_always_star_race_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.kind.to_ascii_lowercase().contains("assume"))
        .expect("initial assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact == "initial_entry_ineligible:time_zero_writer_race")
    );
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "assumption_scheduling" && fact.kind == "cross_initial_process_order"
    }));
}

#[test]
fn sensitivity_only_read_triggers_ordinary_always_star_time_zero_race() {
    let result = compile_fixture("trigger_only_sensitivity_race_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.kind.to_ascii_lowercase().contains("assume"))
        .expect("initial assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact == "initial_entry_ineligible:time_zero_writer_race")
    );
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "assumption_scheduling" && fact.kind == "cross_initial_process_order"
    }));
}

#[test]
fn empty_effective_always_star_sensitivity_fails_closed() {
    for (fixture, expected_kind) in [
        (
            "always_star_no_read_unsupported",
            "empty_always_star_sensitivity",
        ),
        (
            "always_star_local_only_read_unsupported",
            "unrepresented_local_always_star_sensitivity",
        ),
    ] {
        let result = compile_fixture(fixture);
        assert!(result.ok, "{fixture}: {}", diagnostic_summary(&result));
        assert!(!result.complete, "{fixture}");
        assert!(result.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics" && fact.kind == expected_kind
        }));
        assert!(
            result
                .procedures
                .iter()
                .all(|procedure| !procedure.supported),
            "{fixture}: {:#?}",
            result.procedures
        );
        assert!(
            !result.assignments.is_empty()
                && result
                    .assignments
                    .iter()
                    .all(|assignment| !assignment.supported),
            "{fixture}: {:#?}",
            result.assignments
        );
    }
}

#[test]
fn repeated_instance_always_star_without_exact_mapping_fails_closed() {
    let result = compile_fixture("repeated_instance_always_star");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let missing = result
        .unsupported
        .iter()
        .find(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "missing_always_star_sensitivity"
        })
        .expect("noncanonical repeated procedure must be rejected");
    assert!(
        result
            .procedures
            .iter()
            .any(|procedure| procedure.id == missing.owner && !procedure.supported),
        "missing owner {} was not rejected: {:#?}",
        missing.owner,
        result.procedures
    );
    assert!(
        result
            .assignments
            .iter()
            .any(|assignment| assignment.owner == missing.owner && !assignment.supported),
        "missing owner {} retained executable assignments: {:#?}",
        missing.owner,
        result.assignments
    );
}

#[test]
fn hierarchically_driven_procedure_local_always_star_read_fails_closed() {
    let result = compile_fixture("local_hierarchical_trigger_race_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let unsupported = result
        .unsupported
        .iter()
        .find(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "unrepresented_local_always_star_sensitivity"
        })
        .expect("procedure-local omitted sensitivity must be explicit");
    let procedure = result
        .procedures
        .iter()
        .find(|procedure| procedure.id == unsupported.owner)
        .expect("unsupported procedure owner");
    assert!(!procedure.supported, "{procedure:#?}");
    assert!(
        result
            .assignments
            .iter()
            .filter(|assignment| assignment.owner == procedure.id)
            .all(|assignment| !assignment.supported),
        "{:#?}",
        result.assignments
    );
}

#[test]
fn non_integral_procedural_predicates_and_hidden_real_subtrees_fail_closed() {
    let result = compile_fixture("non_integral_procedural_predicates_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "control" && fact.kind == "non_integral_procedural_predicate"
    }));
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "expression_type" && fact.kind == "non_integral_executable_expression"
    }));
    let procedure = result
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_predicates"))
        .expect("predicate procedure");
    assert!(!procedure.supported, "{procedure:#?}");
    let assignments = result
        .assignments
        .iter()
        .filter(|assignment| assignment.owner == procedure.id)
        .collect::<Vec<_>>();
    assert!(!assignments.is_empty());
    assert!(
        assignments.iter().all(|assignment| !assignment.supported),
        "{assignments:#?}"
    );
    assert!(assignments.iter().any(|assignment| {
        assignment
            .control_guard
            .contains("unsupported(non_integral_procedural_predicate)")
    }));
    let embedded = assignments_to(&result, "embedded_real_o")
        .into_iter()
        .next()
        .expect("embedded real assignment");
    assert!(!embedded.supported, "{embedded:#?}");
}

#[test]
fn non_integral_event_iff_invalidates_event_procedure_and_assignments() {
    let result = compile_fixture("non_integral_event_iff_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "event_control" && fact.kind == "non_integral_event_iff_predicate"
    }));
    let procedure = result
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_event_iff"))
        .expect("event iff procedure");
    assert!(!procedure.supported, "{procedure:#?}");
    let event = procedure
        .events
        .iter()
        .find(|event| !event.iff_expression.is_empty())
        .expect("iff event");
    assert!(!event.supported, "{event:#?}");
    assert!(
        result
            .assignments
            .iter()
            .filter(|assignment| assignment.owner == procedure.id)
            .all(|assignment| !assignment.supported),
        "{:#?}",
        result.assignments
    );
}

#[test]
fn non_integral_immediate_property_disable_and_clock_iff_predicates_fail_closed() {
    let result = compile_fixture("non_integral_assertion_predicates_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    for (category, kind) in [
        ("assertion", "non_integral_immediate_predicate"),
        ("assertion", "non_integral_property_predicate"),
        ("assertion_disable", "non_integral_disable_predicate"),
        ("event_control", "non_integral_event_iff_predicate"),
    ] {
        assert!(
            result
                .unsupported
                .iter()
                .any(|fact| fact.category == category && fact.kind == kind),
            "missing {category}::{kind}: {:#?}",
            result.unsupported
        );
    }
    let immediate = result
        .assertions
        .iter()
        .find(|assertion| {
            assertion.kind.to_ascii_lowercase().contains("assume")
                && assertion
                    .operator_facts
                    .iter()
                    .any(|fact| fact == "immediate")
        })
        .expect("real-cast immediate assumption");
    assert!(!immediate.supported, "{immediate:#?}");
    assert!(!immediate.initial_entry_eligible, "{immediate:#?}");
    for name in [
        "RealLiteralProperty_A",
        "StringProperty_A",
        "RealCompareProperty_A",
        "RealDisable_A",
        "RealClockIff_A",
    ] {
        let assertion = result
            .assertions
            .iter()
            .find(|assertion| assertion.name == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        assert!(!assertion.supported, "{name}: {assertion:#?}");
    }
    let clock_iff = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "RealClockIff_A")
        .expect("clock iff assertion");
    assert!(
        clock_iff
            .clock_events
            .iter()
            .any(|event| { !event.iff_expression.is_empty() && !event.supported })
    );
}

#[test]
fn slang_coalesced_nested_explicit_casts_fail_closed_in_every_executable_context() {
    let result = compile_fixture("nested_explicit_casts_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);

    let nested_cast_facts = result
        .unsupported
        .iter()
        .filter(|fact| fact.kind == "coalesced_nested_explicit_conversion")
        .collect::<Vec<_>>();
    assert!(
        nested_cast_facts.len() >= 15,
        "missing nested-cast contexts: {:#?}",
        result.unsupported
    );
    for category in [
        "control",
        "expression_type",
        "event_control",
        "assertion",
        "assertion_disable",
    ] {
        assert!(
            nested_cast_facts
                .iter()
                .any(|fact| fact.category == category),
            "missing {category} nested-cast rejection: {nested_cast_facts:#?}"
        );
    }
    assert!(nested_cast_facts.iter().all(|fact| {
        fact.message.contains("Slang v11") && fact.message.contains("intermediate semantic type")
    }));

    let continuous = assignments_to(&result, "continuous_o")
        .into_iter()
        .next()
        .expect("nested-cast continuous assignment");
    assert!(!continuous.supported, "{continuous:#?}");
    let declaration_continuous = assignments_to(&result, "declaration_continuous_w")
        .into_iter()
        .find(|assignment| assignment.kind == "continuous")
        .expect("nested-cast net-declaration continuous assignment");
    assert!(
        !declaration_continuous.supported,
        "{declaration_continuous:#?}"
    );

    let values = result
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_values"))
        .expect("values procedure");
    assert!(!values.supported, "{values:#?}");
    let values_assignments = result
        .assignments
        .iter()
        .filter(|assignment| assignment.owner == values.id)
        .collect::<Vec<_>>();
    assert!(values_assignments.iter().any(|assignment| {
        assignment.kind == "automatic_variable_initializer_blocking" && !assignment.supported
    }));
    assert!(
        values_assignments
            .iter()
            .all(|assignment| !assignment.supported),
        "{values_assignments:#?}"
    );
    assert!(values_assignments.iter().any(|assignment| {
        assignment
            .control_guard
            .contains("unsupported(coalesced_nested_explicit_conversion)")
    }));

    let port = result
        .port_connections
        .iter()
        .find(|connection| {
            connection.instance_path.ends_with("u_sink")
                && connection.port_path.ends_with("value_i")
        })
        .expect("nested-cast input port connection");
    assert!(!port.supported, "{port:#?}");

    let event_procedure = result
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_event"))
        .expect("event iff procedure");
    assert!(!event_procedure.supported, "{event_procedure:#?}");
    assert!(
        event_procedure
            .events
            .iter()
            .any(|event| { !event.iff_expression.is_empty() && !event.supported })
    );
    assert!(
        result
            .assignments
            .iter()
            .filter(|assignment| assignment.owner == event_procedure.id)
            .all(|assignment| !assignment.supported)
    );

    let immediate = result
        .assertions
        .iter()
        .find(|assertion| {
            assertion
                .operator_facts
                .iter()
                .any(|operator| operator == "immediate")
        })
        .expect("nested-cast immediate assumption");
    assert!(!immediate.supported, "{immediate:#?}");
    assert!(!immediate.initial_entry_eligible, "{immediate:#?}");
    assert!(
        immediate
            .operator_facts
            .iter()
            .any(|operator| operator == "unsupported:coalesced_nested_explicit_conversion")
    );

    let lossy = result
        .assertions
        .iter()
        .find(|assertion| assertion.body_expression.contains("longint"))
        .expect("lossy longint-real round-trip assumption");
    assert!(!lossy.supported, "{lossy:#?}");
    assert!(!lossy.initial_entry_eligible, "{lossy:#?}");
    assert!(
        lossy
            .operator_facts
            .iter()
            .any(|operator| operator == "unsupported:coalesced_nested_explicit_conversion")
    );
    assert!(
        !lossy
            .operator_facts
            .iter()
            .any(|operator| operator == "initial_entry_ineligible:multiple_initial_processes")
    );

    let property = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "NestedProperty_A")
        .expect("nested-cast concurrent property");
    assert!(!property.supported, "{property:#?}");
    assert!(
        property
            .operator_facts
            .iter()
            .any(|operator| operator == "unsupported:coalesced_nested_explicit_conversion")
    );
    assert!(
        property
            .clock_events
            .iter()
            .any(|event| { !event.iff_expression.is_empty() && !event.supported })
    );

    let default_property = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "DefaultNestedProperty_A")
        .expect("default clock / disable nested-cast property");
    assert!(!default_property.supported, "{default_property:#?}");
    assert!(
        default_property
            .clock_events
            .iter()
            .any(|event| !event.iff_expression.is_empty() && !event.supported)
    );
    assert!(default_property.disable_expression.contains("int'(real'"));
    assert!(result.unsupported.iter().any(|fact| {
        fact.owner.ends_with("DefaultNestedProperty_A")
            && fact.category == "assertion_disable"
            && fact.kind == "coalesced_nested_explicit_conversion"
    }));
    assert!(
        default_property
            .operator_facts
            .iter()
            .any(|operator| operator == "unsupported:coalesced_nested_explicit_conversion")
    );
}

#[test]
fn whole_fixed_unpacked_array_executable_values_fail_closed() {
    let result = compile_fixture("whole_fixed_unpacked_array_expressions_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);

    let array_facts = result
        .unsupported
        .iter()
        .filter(|fact| fact.kind == "whole_fixed_unpacked_array_executable_value")
        .collect::<Vec<_>>();
    assert!(array_facts.len() >= 6, "{:#?}", result.unsupported);
    for category in ["control", "expression_type", "assertion"] {
        assert!(
            array_facts.iter().any(|fact| fact.category == category),
            "missing {category} whole-array rejection: {array_facts:#?}"
        );
    }
    assert!(array_facts.iter().all(|fact| {
        fact.message.contains("fixed unpacked array")
            && fact
                .message
                .contains("structural base of an element select")
    }));

    let procedure = result
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_compare"))
        .expect("whole-array comparison procedure");
    assert!(!procedure.supported, "{procedure:#?}");
    assert!(
        result
            .assignments
            .iter()
            .filter(|assignment| assignment.owner == procedure.id)
            .all(|assignment| !assignment.supported)
    );
    let continuous = assignments_to(&result, "continuous_o")
        .into_iter()
        .next()
        .expect("whole-array continuous comparison");
    assert!(!continuous.supported, "{continuous:#?}");
    let property = result
        .assertions
        .iter()
        .find(|assertion| assertion.name == "WholeArrayProperty_A")
        .expect("whole-array property");
    assert!(!property.supported, "{property:#?}");
    assert!(
        property.operator_facts.iter().any(|operator| {
            operator == "unsupported:whole_fixed_unpacked_array_executable_value"
        })
    );
}

#[test]
fn fixed_unpacked_arrays_remain_supported_as_ports_and_element_select_bases() {
    let result = compile_fixture("fixed_array_structural_uses");
    assert_supported(&result, "fixed_array_structural_uses");
    assert!(!result.unsupported.iter().any(|fact| {
        fact.kind == "whole_fixed_unpacked_array_executable_value"
            || fact.kind == "coalesced_nested_explicit_conversion"
    }));

    let values = result
        .symbols
        .iter()
        .find(|symbol| symbol.path == "fixed_array_structural_uses.values_i")
        .expect("top fixed-array input");
    assert!(!values.is_integral, "{values:#?}");
    assert_eq!(values.unpacked_ranges.len(), 1, "{values:#?}");

    let connection = result
        .port_connections
        .iter()
        .find(|connection| {
            connection.instance_path.ends_with("u_child")
                && connection.port_path.ends_with("values_i")
        })
        .expect("fixed-array structural port connection");
    assert!(connection.supported, "{connection:#?}");
    assert!(
        result
            .assignments
            .iter()
            .filter(|assignment| {
                assignment.lhs_symbols.iter().any(|symbol| {
                    path_is(symbol, "local_selected_o") || path_is(symbol, "selected_o")
                })
            })
            .all(|assignment| assignment.supported)
    );
}

#[test]
fn initial_design_state_blocking_and_nonblocking_writes_fail_closed() {
    let result = compile_fixture("initial_procedural_writes_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    for target in ["blocking_o", "nonblocking_o"] {
        let assignment = assignments_to(&result, target)
            .into_iter()
            .next()
            .unwrap_or_else(|| panic!("missing {target} assignment"));
        assert!(!assignment.supported, "{target}: {assignment:#?}");
    }
    assert_eq!(
        result
            .unsupported
            .iter()
            .filter(|fact| {
                fact.category == "assignment" && fact.kind == "initial_procedural_write"
            })
            .count(),
        2,
        "{:#?}",
        result.unsupported
    );
    assert!(
        result
            .procedures
            .iter()
            .all(|procedure| !procedure.supported)
    );
}

#[test]
fn nonblocking_assignment_in_implicit_comb_procedure_fails_closed() {
    let result = compile_fixture("implicit_comb_nba_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assignment = assignments_to(&result, "result_o")
        .into_iter()
        .next()
        .expect("implicit-comb NBA");
    assert_eq!(assignment.kind, "nonblocking");
    assert!(!assignment.supported, "{assignment:#?}");
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "assignment" && fact.kind == "nonblocking_in_implicit_comb"
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn overlapping_procedural_lvalue_occurrences_fail_closed() {
    let result = compile_fixture("procedural_lvalue_overlap_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let overlap_facts = result
        .unsupported
        .iter()
        .filter(|fact| {
            fact.category == "assignment_lvalue"
                && fact.kind == "overlapping_procedural_lvalue_occurrences"
        })
        .count();
    assert_eq!(overlap_facts, 2, "{:#?}", result.unsupported);
    for target in ["comb_o", "seq_o"] {
        assert!(
            assignments_to(&result, target)
                .iter()
                .any(|assignment| !assignment.supported),
            "missing rejected overlap assignment for {target}: {:#?}",
            result.assignments
        );
    }
}

#[test]
fn timed_initial_assumptions_and_blocking_state_updates_fail_closed() {
    let result = compile_fixture("initial_timing_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "p_delayed_assumption" || fact.name == "Delayed_M")
        .expect("delayed immediate assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "assignment" && fact.kind == "event_controlled_blocking_state_write"
        }),
        "{:#?}",
        result.unsupported
    );
}

#[test]
fn initial_assumption_racing_with_time_zero_always_comb_fails_closed() {
    let result = compile_fixture("initial_always_comb_race_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "p_initial_assumption" || fact.name == "Entry_M")
        .expect("initial immediate assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact == "initial_entry_ineligible:time_zero_writer_race"),
        "{assumption:#?}"
    );
}

#[test]
fn always_comb_immediate_assumption_read_before_write_fails_closed() {
    let result = compile_fixture("always_comb_assertion_read_before_write_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "immediate_assertion_read_before_later_write"
                && path_is(&fact.owner, "observed")
        }),
        "{:#?}",
        result.unsupported
    );
    assert!(
        result
            .assertions
            .iter()
            .any(|assertion| !assertion.supported),
        "{:#?}",
        result.assertions
    );
}

#[test]
fn direct_continuous_and_implicit_port_processes_are_time_zero_writer_origins() {
    for fixture in [
        "direct_continuous_race_unsupported",
        "direct_continuous_port_race_unsupported",
        "input_port_race_unsupported",
    ] {
        let result = compile_fixture(fixture);
        assert!(result.ok, "{fixture}: {}", diagnostic_summary(&result));
        assert!(!result.complete, "{fixture}");
        let assumption = result
            .assertions
            .iter()
            .find(|fact| fact.kind.to_ascii_lowercase().contains("assume"))
            .unwrap_or_else(|| {
                panic!(
                    "{fixture}: missing initial immediate assumption: {:#?}",
                    result.assertions
                )
            });
        assert!(
            !assumption.initial_entry_eligible,
            "{fixture}: {assumption:#?}"
        );
        assert!(!assumption.supported, "{fixture}: {assumption:#?}");
        assert!(
            assumption
                .operator_facts
                .iter()
                .any(|fact| fact == "initial_entry_ineligible:time_zero_writer_race"),
            "{fixture}: {assumption:#?}"
        );
    }
}

#[test]
fn dynamic_select_may_write_does_not_suppress_a_preentry_read() {
    let result = compile_fixture("dynamic_select_prior_write_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "ordered_read_before_later_write"
                && path_is(&fact.owner, "value")
        }),
        "{:#?}",
        result.unsupported
    );
    assert!(result.unsupported.iter().any(|fact| {
        fact.category == "combinational_semantics"
            && fact.kind == "immediate_assertion_read_before_later_write"
            && path_is(&fact.owner, "value")
    }));
    assert!(result.assertions.iter().any(|assertion| {
        !assertion.supported
            && assertion
                .referenced_symbols
                .iter()
                .any(|path| path_is(path, "value"))
    }));
}

#[test]
fn compound_assignment_fails_closed_before_executable_equation_export() {
    let result = compile_fixture("compound_assignment_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    let assignment = assignments_to(&result, "value_o")
        .into_iter()
        .next()
        .expect("compound assignment fact");
    assert!(!assignment.supported, "{assignment:#?}");
    assert!(
        assignment
            .rhs_symbols
            .iter()
            .any(|path| path_is(path, "value_o")),
        "implicit lvalue read was not retained even on the rejected fact: {assignment:#?}"
    );
    assert!(
        result
            .unsupported
            .iter()
            .any(|fact| { fact.category == "assignment" && fact.kind == "compound_operator" })
    );
}

#[test]
fn net_declaration_assignment_is_a_complete_supported_continuous_driver() {
    let result = compile_fixture("net_declaration_assignment_supported");
    assert_supported(&result, "net_declaration_assignment_supported");
    let observed = assignments_to(&result, "observed");
    assert_eq!(observed.len(), 1, "{:#?}", result.assignments);
    assert_eq!(observed[0].kind, "continuous");
    assert!(observed[0].supported, "{:#?}", observed[0]);
    assert!(
        observed[0]
            .rhs_symbols
            .iter()
            .any(|path| path_is(path, "data_i"))
    );
    assert!(
        !result.unsupported.iter().any(|fact| {
            fact.category == "scope" && fact.kind == "compilation_unit_declaration"
        })
    );
}

#[test]
fn net_declaration_assignments_use_continuous_scheduling_and_cycle_analysis() {
    let result = compile_fixture("net_declaration_assignment_unsupported");
    assert!(result.ok, "{}", diagnostic_summary(&result));
    assert!(!result.complete);
    for target in ["observed", "cycle_a", "cycle_b"] {
        let assignments = assignments_to(&result, target);
        assert_eq!(assignments.len(), 1, "{target}: {:#?}", result.assignments);
        assert_eq!(assignments[0].kind, "continuous", "{target}");
    }
    assert!(
        result.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics" && fact.kind == "combinational_cycle"
        }),
        "declaration-form continuous cycle escaped: {:#?}",
        result.unsupported
    );
    let assumption = result
        .assertions
        .iter()
        .find(|fact| fact.name == "Entry_M" || fact.name == "p_initial")
        .expect("initial assumption");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
}

#[test]
fn static_variable_initializers_fail_closed_without_becoming_same_step_drivers() {
    let raw = compile_fixture("static_variable_initializer_unsupported");
    assert!(raw.ok, "{}", diagnostic_summary(&raw));
    assert!(!raw.complete);

    let initialized = assignments_to(&raw, "initialized_q");
    assert_eq!(initialized.len(), 1, "{:#?}", raw.assignments);
    assert_eq!(
        initialized[0].kind,
        "static_variable_initializer_pre_process_scheduling_unknown"
    );
    assert!(!initialized[0].supported, "{:#?}", initialized[0]);
    assert!(
        initialized[0]
            .rhs_symbols
            .iter()
            .any(|path| path_is(path, "seed_i"))
    );

    let net = assignments_to(&raw, "net_q");
    assert_eq!(net.len(), 1, "{:#?}", raw.assignments);
    assert_eq!(net[0].kind, "continuous");
    assert!(net[0].supported, "{:#?}", net[0]);

    let package_initializer = raw
        .assignments
        .iter()
        .find(|assignment| {
            assignment.lhs_symbols.iter().any(|path| {
                path.ends_with("package_q")
                    && assignment.kind
                        == "static_variable_initializer_pre_process_scheduling_unknown"
            })
        })
        .expect("package static initializer evidence");
    assert!(!package_initializer.supported);
    let procedural_static = raw
        .assignments
        .iter()
        .find(|assignment| {
            assignment.owner.contains("p_static_local")
                && assignment.kind == "static_variable_initializer_pre_process_scheduling_unknown"
        })
        .expect("procedural static initializer evidence");
    assert!(!procedural_static.supported);
    assert!(raw.unsupported.iter().any(|fact| {
        fact.category == "declaration_initializer"
            && fact.kind == "static_pre_process_phase_unmodeled"
            && path_is(&fact.owner, "initialized_q")
    }));

    let ir = convert_frontend_result(raw, &manifest_root()).expect("converted static initializer");
    let initialized_path = ir
        .drivers
        .iter()
        .find(|driver| path_is(&driver.target, "initialized_q"))
        .expect("converted variable initializer")
        .target
        .clone();
    let net_path = ir
        .drivers
        .iter()
        .find(|driver| path_is(&driver.target, "net_q"))
        .expect("converted net declaration assignment")
        .target
        .clone();
    let seed_path = ir
        .symbols
        .iter()
        .find(|symbol| path_is(&symbol.hierarchical_name, "seed_i"))
        .expect("seed symbol")
        .hierarchical_name
        .clone();
    let mut builder = GraphBuilder::default();
    for driver in &ir.drivers {
        builder
            .add_driver_dependencies(driver)
            .expect("bounded declaration driver evidence");
    }
    let graph = builder.finish(&BTreeSet::new());
    let initialization_edges = graph
        .edges
        .iter()
        .filter(|edge| edge.to_name == initialized_path)
        .collect::<Vec<_>>();
    assert!(!initialization_edges.is_empty());
    assert!(initialization_edges.iter().all(|edge| edge.conservative));
    assert!(
        initialization_edges
            .iter()
            .any(|edge| edge.step_relation == "unknown_region_may_same_step")
    );
    assert!(
        initialization_edges
            .iter()
            .any(|edge| edge.step_relation == "unknown_region_may_next_step")
    );
    assert!(
        !initialization_edges
            .iter()
            .any(|edge| edge.step_relation == "same_step" || edge.step_relation == "next_step")
    );
    assert!(graph.edges.iter().any(|edge| {
        edge.from_name == seed_path
            && edge.to_name == net_path
            && edge.kind == EdgeKind::SameStep
            && edge.step_relation == "same_step"
            && !edge.conservative
    }));
}

#[test]
fn uninitialized_automatic_local_invalidates_its_procedure_but_not_initialized_peers() {
    let raw = compile_fixture("automatic_uninitialized_local_unsupported");
    assert!(raw.ok, "{}", diagnostic_summary(&raw));
    assert!(!raw.complete);
    assert!(raw.unsupported.iter().any(|fact| {
        fact.category == "declaration_initializer"
            && fact.kind == "automatic_default_per_entry_unmodeled"
            && path_is(&fact.owner, "temporary")
    }));

    let partial = raw
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_partial"))
        .expect("partial procedure");
    assert!(!partial.supported, "{partial:#?}");
    let partial_assignments = raw
        .assignments
        .iter()
        .filter(|assignment| assignment.owner == partial.id)
        .collect::<Vec<_>>();
    assert_eq!(partial_assignments.len(), 2, "{partial_assignments:#?}");
    assert!(
        partial_assignments
            .iter()
            .all(|assignment| !assignment.supported)
    );

    let initialized = raw
        .procedures
        .iter()
        .find(|procedure| procedure.id.contains("p_initialized"))
        .expect("initialized procedure");
    assert!(initialized.supported, "{initialized:#?}");
    let initialized_assignments = raw
        .assignments
        .iter()
        .filter(|assignment| assignment.owner == initialized.id)
        .collect::<Vec<_>>();
    assert_eq!(
        initialized_assignments.len(),
        2,
        "{initialized_assignments:#?}"
    );
    assert!(
        initialized_assignments
            .iter()
            .all(|assignment| assignment.supported)
    );
    assert!(
        initialized_assignments
            .iter()
            .any(|assignment| { assignment.kind == "automatic_variable_initializer_blocking" })
    );

    let ir = convert_frontend_result(raw, &manifest_root()).expect("converted automatic-local IR");
    let partial_path = ir
        .drivers
        .iter()
        .find(|driver| path_is(&driver.target, "partial_q"))
        .expect("partial output driver")
        .target
        .clone();
    let initialized_path = ir
        .drivers
        .iter()
        .find(|driver| path_is(&driver.target, "initialized_q"))
        .expect("initialized output driver")
        .target
        .clone();
    let mut builder = GraphBuilder::default();
    for driver in &ir.drivers {
        builder
            .add_driver_dependencies(driver)
            .expect("bounded automatic-local driver evidence");
    }
    let graph = builder.finish(&BTreeSet::from([
        partial_path.clone(),
        initialized_path.clone(),
    ]));
    assert!(graph.edges.iter().any(|edge| {
        edge.from_name == "$nondet"
            && edge.to_name == partial_path
            && edge.kind == EdgeKind::NextStep
            && edge.conservative
    }));
    assert!(
        !graph
            .edges
            .iter()
            .any(|edge| { edge.from_name == "$nondet" && edge.to_name == initialized_path })
    );
}

#[test]
fn automatic_default_invalidation_covers_owned_initial_assumptions() {
    let raw = compile_fixture("automatic_default_initial_assumption_unsupported");
    assert!(raw.ok, "{}", diagnostic_summary(&raw));
    assert!(!raw.complete);
    assert_eq!(raw.procedures.len(), 1, "{:#?}", raw.procedures);
    assert!(!raw.procedures[0].supported);
    let assumption = raw.assertions.first().expect("initial assumption fact");
    assert!(!assumption.supported, "{assumption:#?}");
    assert!(!assumption.initial_entry_eligible, "{assumption:#?}");
    assert!(
        assumption
            .operator_facts
            .iter()
            .any(|fact| fact == "unsupported:automatic_default_per_entry_unmodeled")
    );

    let ir = convert_frontend_result(raw, &manifest_root())
        .expect("converted automatic-default assumption boundary");
    let converted = ir.assumptions.first().expect("converted assumption");
    assert_eq!(converted.class, "unsupported_constraint");
    assert_ne!(converted.class, "initial_state_constraint");
    assert!(!converted.invariant_eligible);
    assert!(
        converted
            .operator_facts
            .iter()
            .any(|fact| fact == "unsupported:automatic_default_per_entry_unmodeled")
    );
}

#[test]
fn automatic_default_invalidation_covers_owned_always_comb_assertions() {
    let raw = compile_fixture("automatic_default_comb_assertion_unsupported");
    assert!(raw.ok, "{}", diagnostic_summary(&raw));
    assert!(!raw.complete);
    assert_eq!(raw.procedures.len(), 1, "{:#?}", raw.procedures);
    assert!(!raw.procedures[0].supported);
    assert_eq!(raw.assertions.len(), 1, "{:#?}", raw.assertions);
    assert!(raw.assertions.iter().all(|assertion| {
        !assertion.supported
            && !assertion.initial_entry_eligible
            && assertion
                .operator_facts
                .iter()
                .any(|fact| fact == "unsupported:automatic_default_per_entry_unmodeled")
    }));
    assert!(raw.assertions.iter().any(|assertion| {
        assertion
            .operator_facts
            .iter()
            .any(|fact| fact == "immediate")
    }));

    let ir = convert_frontend_result(raw, &manifest_root())
        .expect("converted automatic-default assertion boundary");
    assert_eq!(ir.assertions.len(), 1, "{:#?}", ir.assertions);
    assert!(ir.assertions.iter().all(|converted| {
        converted.lowering_support == "conservative_only_facade_unsupported"
            && converted
                .operator_facts
                .iter()
                .any(|fact| fact == "unsupported:automatic_default_per_entry_unmodeled")
    }));
}

#[test]
fn automatic_default_invalidation_covers_owned_concurrent_assertions() {
    let raw = compile_fixture("automatic_default_concurrent_assertion_unsupported");
    assert!(raw.ok, "{}", diagnostic_summary(&raw));
    assert!(!raw.complete);
    assert_eq!(raw.procedures.len(), 1, "{:#?}", raw.procedures);
    assert!(!raw.procedures[0].supported);
    let assertion = raw
        .assertions
        .first()
        .expect("procedural concurrent assertion fact");
    assert!(!assertion.supported, "{assertion:#?}");
    assert!(!assertion.initial_entry_eligible, "{assertion:#?}");
    for marker in [
        "unsupported:procedural_concurrent_activation",
        "unsupported:automatic_default_per_entry_unmodeled",
    ] {
        assert!(
            assertion.operator_facts.iter().any(|fact| fact == marker),
            "missing {marker}: {assertion:#?}"
        );
    }
    assert!(
        !raw.unsupported.iter().any(|fact| {
            fact.category == "combinational_semantics"
                && fact.kind == "missing_immediate_condition_value_path"
        }),
        "concurrent properties must not enter immediate-only ValuePath analysis: {:#?}",
        raw.unsupported
    );

    let ir = convert_frontend_result(raw, &manifest_root())
        .expect("converted automatic-default concurrent assertion boundary");
    let converted = ir.assertions.first().expect("converted assertion");
    assert_eq!(
        converted.lowering_support,
        "conservative_only_facade_unsupported"
    );
    assert!(
        converted
            .operator_facts
            .iter()
            .any(|fact| fact == "unsupported:automatic_default_per_entry_unmodeled")
    );
}
