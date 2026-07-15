use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use vigil::ffi::{self, CompileRequest};
use vigil::lowering::{
    DriverBindingContext, IndexedDirection, LExpr, LValue, LoweringError, ProcStmt,
    ProcessEventKind, lower_process, process_event_step, try_lower_process,
    validate_driver_correspondence, with_async_reset,
};
use vigil::{BitRange, DriverIr, SourceLocation, TypeIr};

fn loc(file: &str, line: u32) -> SourceLocation {
    SourceLocation {
        file: format!("tests/fixtures/{file}.sv"),
        line,
        column: 3,
    }
}

fn states(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|name| (*name).to_string()).collect()
}

fn predicate_type() -> TypeIr {
    TypeIr {
        kind: "logic".into(),
        integral: true,
        width: 1,
        signed: false,
        four_state: true,
        packed_ranges: vec![],
        unpacked_dimensions: vec![],
    }
}

fn predicate(expression: LExpr) -> LExpr {
    LExpr::typed(expression, predicate_type())
}

fn invalid_nested_predicate_types() -> Vec<TypeIr> {
    vec![
        TypeIr {
            kind: "real".into(),
            integral: false,
            width: 64,
            signed: true,
            four_state: false,
            packed_ranges: vec![],
            unpacked_dimensions: vec![],
        },
        TypeIr {
            kind: "zero_width_logic".into(),
            integral: true,
            width: 0,
            signed: false,
            four_state: true,
            packed_ranges: vec![],
            unpacked_dimensions: vec![],
        },
        TypeIr {
            kind: "logic$[0:1]".into(),
            integral: true,
            width: 1,
            signed: false,
            four_state: true,
            packed_ranges: vec![],
            unpacked_dimensions: vec![BitRange {
                left: 0,
                right: 1,
                width: 2,
                direction: "upto".into(),
            }],
        },
        TypeIr {
            kind: "logic[7:0]".into(),
            integral: true,
            width: 8,
            signed: false,
            four_state: true,
            packed_ranges: vec![BitRange {
                left: 7,
                right: 0,
                width: 7,
                direction: "downto".into(),
            }],
            unpacked_dimensions: vec![],
        },
        TypeIr {
            kind: "logic[7:0]-bad-direction".into(),
            integral: true,
            width: 8,
            signed: false,
            four_state: true,
            packed_ranges: vec![BitRange {
                left: 7,
                right: 0,
                width: 8,
                direction: "upto".into(),
            }],
            unpacked_dimensions: vec![],
        },
        TypeIr {
            kind: "logic[1:0][1:0]-bad-product".into(),
            integral: true,
            width: 8,
            signed: false,
            four_state: true,
            packed_ranges: vec![
                BitRange {
                    left: 1,
                    right: 0,
                    width: 2,
                    direction: "downto".into(),
                },
                BitRange {
                    left: 1,
                    right: 0,
                    width: 2,
                    direction: "downto".into(),
                },
            ],
            unpacked_dimensions: vec![],
        },
    ]
}

fn blocking(target: &str, value: LExpr, file: &str, line: u32) -> ProcStmt {
    ProcStmt::Blocking {
        target: target.into(),
        value,
        location: loc(file, line),
    }
}

fn nonblocking(target: &str, value: LExpr, file: &str, line: u32) -> ProcStmt {
    ProcStmt::Nonblocking {
        target: target.into(),
        value,
        location: loc(file, line),
    }
}

#[test]
fn nonblocking_right_hand_sides_observe_old_state() {
    let body = ProcStmt::Block(vec![
        nonblocking("first_q", LExpr::var("data_i"), "nba_old_state", 17),
        nonblocking("second_q", LExpr::var("first_q"), "nba_old_state", 18),
    ]);
    let lowered = lower_process("nba_old_state.ff", &body, &states(&["first_q", "second_q"]));

    assert_eq!(lowered.next_state["first_q"].to_string(), "data_i");
    assert_eq!(lowered.next_state["second_q"].to_string(), "first_q");
    assert!(
        !lowered.next_state["second_q"]
            .to_string()
            .contains("data_i")
    );
    assert!(
        lowered
            .drivers
            .iter()
            .all(|driver| { driver.kind == "nonblocking_sampled_rhs_lhs_update_later" })
    );
    assert_eq!(lowered.drivers[0].priority, 0);
    assert_eq!(lowered.drivers[1].priority, 1);
}

#[test]
fn ordered_blocking_updates_feed_later_statements_immediately() {
    let body = ProcStmt::Block(vec![
        blocking("temporary", LExpr::var("a_i"), "blocking_order", 11),
        blocking("first_o", LExpr::var("temporary"), "blocking_order", 12),
        blocking("temporary", LExpr::var("b_i"), "blocking_order", 13),
        blocking("second_o", LExpr::var("temporary"), "blocking_order", 14),
    ]);
    let lowered = lower_process("blocking_order.comb", &body, &BTreeSet::new());

    assert_eq!(lowered.combinational_values["first_o"].to_string(), "a_i");
    assert_eq!(lowered.combinational_values["second_o"].to_string(), "b_i");
    assert_eq!(lowered.combinational_values["temporary"].to_string(), "b_i");
    assert_eq!(
        lowered
            .drivers
            .iter()
            .map(|driver| driver.priority)
            .collect::<Vec<_>>(),
        [0, 1, 2, 3]
    );
    assert!(
        lowered
            .drivers
            .iter()
            .all(|driver| { driver.kind == "blocking_ordered_same_step" })
    );
}

#[test]
fn missing_sequential_else_is_an_explicit_hold() {
    let body = ProcStmt::If {
        condition: predicate(LExpr::var("enable_i")),
        then_stmt: Box::new(nonblocking(
            "value_q",
            LExpr::var("data_i"),
            "conditional_hold",
            16,
        )),
        else_stmt: None,
        location: loc("conditional_hold", 15),
    };
    let lowered = lower_process("conditional_hold.ff", &body, &states(&["value_q"]));

    assert_eq!(
        lowered.next_state["value_q"].to_string(),
        "ite(((|enable_i) === 1'b1), data_i, value_q)"
    );
    assert_eq!(lowered.drivers[0].guard, "((|enable_i) === 1'b1)");
    assert!(
        lowered.drivers[0]
            .rhs_symbols
            .iter()
            .any(|symbol| symbol == "value_q"),
        "guarded NBA driver omitted the false-guard old-state dependency"
    );
    assert_eq!(lowered.control_reads, BTreeSet::from(["enable_i".into()]));
}

#[test]
fn later_assignment_has_priority_when_both_nonblocking_writes_execute() {
    let body = ProcStmt::Block(vec![
        nonblocking(
            "value_q",
            LExpr::var("normal_i"),
            "last_assignment_priority",
            16,
        ),
        ProcStmt::If {
            condition: predicate(LExpr::var("override_i")),
            then_stmt: Box::new(nonblocking(
                "value_q",
                LExpr::var("override_value_i"),
                "last_assignment_priority",
                18,
            )),
            else_stmt: None,
            location: loc("last_assignment_priority", 17),
        },
    ]);
    let lowered = lower_process("last_assignment_priority.ff", &body, &states(&["value_q"]));

    assert_eq!(
        lowered.next_state["value_q"].to_string(),
        "ite(((|override_i) === 1'b1), override_value_i, normal_i)"
    );
    assert_eq!(lowered.drivers[0].priority, 0);
    assert_eq!(lowered.drivers[1].priority, 1);
    assert_eq!(lowered.drivers[0].guard, "true");
    assert_eq!(lowered.drivers[1].guard, "((|override_i) === 1'b1)");
}

#[test]
fn four_state_if_guards_send_x_and_z_to_the_else_branch() {
    let body = ProcStmt::If {
        condition: predicate(LExpr::var("condition_i")),
        then_stmt: Box::new(blocking(
            "result_o",
            LExpr::constant("1"),
            "four_state_if",
            10,
        )),
        else_stmt: Some(Box::new(blocking(
            "result_o",
            LExpr::constant("0"),
            "four_state_if",
            12,
        ))),
        location: loc("four_state_if", 9),
    };
    let lowered = lower_process("four_state_if", &body, &BTreeSet::new());
    assert_eq!(lowered.drivers[0].guard, "((|condition_i) === 1'b1)");
    assert_eq!(lowered.drivers[1].guard, "((|condition_i) !== 1'b1)");
    assert_eq!(
        lowered.combinational_values["result_o"].to_string(),
        "ite(((|condition_i) === 1'b1), 1, 0)"
    );
}

#[test]
fn qualified_builtin_atom_type_is_a_valid_direct_predicate_witness() {
    let condition = LExpr::typed_var(
        "word_i",
        TypeIr {
            kind: "int unsigned".into(),
            integral: true,
            width: 32,
            signed: false,
            four_state: true,
            packed_ranges: vec![],
            unpacked_dimensions: vec![],
        },
    );
    let body = ProcStmt::If {
        condition,
        then_stmt: Box::new(blocking(
            "result_o",
            LExpr::constant("1'b1"),
            "qualified_builtin_predicate",
            4,
        )),
        else_stmt: None,
        location: loc("qualified_builtin_predicate", 3),
    };
    let lowered = try_lower_process("qualified_builtin_predicate", &body, &BTreeSet::new())
        .expect("signedness-qualified builtin atom retains its canonical width");
    assert_eq!(lowered.drivers[0].guard, "((|word_i) === 1'b1)");
}

#[test]
fn nested_unresolved_literal_needs_a_direct_four_state_witness() {
    let condition = |right| {
        predicate(LExpr::binary(
            "===",
            predicate(LExpr::var("value_i")),
            right,
        ))
    };
    let branch = || {
        Box::new(blocking(
            "result_o",
            LExpr::constant("1'b1"),
            "nested_unresolved_literal",
            4,
        ))
    };
    let untyped = ProcStmt::If {
        condition: condition(LExpr::constant("1'bx")),
        then_stmt: branch(),
        else_stmt: None,
        location: loc("nested_unresolved_literal", 3),
    };
    assert!(try_lower_process("untyped_x_operand", &untyped, &BTreeSet::new()).is_err());

    let typed = ProcStmt::If {
        condition: condition(predicate(LExpr::constant("1'bx"))),
        then_stmt: branch(),
        else_stmt: None,
        location: loc("nested_unresolved_literal", 3),
    };
    let lowered = try_lower_process("typed_x_operand", &typed, &BTreeSet::new())
        .expect("direct four-state witness preserves unresolved operand semantics");
    assert_eq!(lowered.drivers[0].guard, "((|(value_i === 1'bx)) === 1'b1)");
}

#[test]
fn sized_predicate_literal_must_match_its_direct_type_width() {
    for literal in ["2'b10", "2", "'h2"] {
        let body = ProcStmt::If {
            condition: predicate(LExpr::constant(literal)),
            then_stmt: Box::new(blocking(
                "result_o",
                LExpr::constant("1'b1"),
                "sized_literal_width",
                4,
            )),
            else_stmt: None,
            location: loc("sized_literal_width", 3),
        };
        let error = try_lower_process("sized_literal_width", &body, &BTreeSet::new())
            .expect_err("a Typed wrapper cannot silently stand in for width conversion");
        assert!(
            error.to_string().contains("explicit Resize node"),
            "{error}"
        );
    }
}

#[test]
fn predicate_literal_payload_must_fit_without_truth_changing_truncation() {
    let int_type = TypeIr {
        kind: "int unsigned".into(),
        integral: true,
        width: 32,
        signed: false,
        four_state: true,
        packed_ranges: vec![],
        unpacked_dimensions: vec![],
    };
    for (name, condition) in [
        ("sized_known", predicate(LExpr::constant("1'b10"))),
        ("sized_unknown", predicate(LExpr::constant("1'bxx"))),
        (
            "unsized_based",
            LExpr::typed_constant("'h100000000", int_type.clone()),
        ),
        (
            "huge_decimal",
            LExpr::typed_constant("4294967296", int_type.clone()),
        ),
    ] {
        let body = ProcStmt::If {
            condition,
            then_stmt: Box::new(blocking(
                "result_o",
                LExpr::constant("1'b1"),
                "literal_payload_width",
                4,
            )),
            else_stmt: None,
            location: loc("literal_payload_width", 3),
        };
        let error = try_lower_process(name, &body, &BTreeSet::new())
            .expect_err("literal payload truncation must fail closed");
        assert!(
            error.to_string().contains("truncate") || error.to_string().contains("overflow"),
            "{name}: {error}"
        );
    }
}

#[test]
fn generic_lowerer_rejects_untyped_non_integral_and_non_fixed_if_conditions() {
    let branch = || {
        Box::new(blocking(
            "result_o",
            LExpr::constant("1'b1"),
            "predicate_type_boundary",
            4,
        ))
    };
    let rejected = [
        (
            "untyped",
            LExpr::constant("1.5"),
            "predicate must carry its Slang-resolved type",
        ),
        (
            "real",
            LExpr::typed(
                LExpr::constant("1.5"),
                TypeIr {
                    kind: "real".into(),
                    integral: false,
                    width: 64,
                    signed: true,
                    four_state: false,
                    packed_ranges: vec![],
                    unpacked_dimensions: vec![],
                },
            ),
            "not integral",
        ),
        (
            "non_fixed",
            LExpr::typed(
                LExpr::var("array_condition"),
                TypeIr {
                    kind: "logic []".into(),
                    integral: true,
                    width: 0,
                    signed: false,
                    four_state: true,
                    packed_ranges: vec![],
                    unpacked_dimensions: vec![BitRange {
                        left: 0,
                        right: 0,
                        width: 0,
                        direction: "dynamic".into(),
                    }],
                },
            ),
            "zero or non-fixed width",
        ),
    ];
    for (name, condition, expected_reason) in rejected {
        let body = ProcStmt::If {
            condition,
            then_stmt: branch(),
            else_stmt: None,
            location: loc("predicate_type_boundary", 3),
        };
        let error = try_lower_process(name, &body, &BTreeSet::new())
            .expect_err("invalid predicate type must fail before reduction-or lowering");
        assert!(
            matches!(error, LoweringError::InvalidPredicateType { .. }),
            "{error:?}"
        );
        assert!(error.to_string().contains(expected_reason), "{error}");
    }
}

#[test]
fn outer_integral_process_guard_cannot_hide_an_invalid_nested_type_witness() {
    for inner_type in invalid_nested_predicate_types() {
        let condition = predicate(LExpr::binary(
            "===",
            LExpr::typed_var("hidden_bad_value", inner_type.clone()),
            LExpr::constant("1'b1"),
        ));
        let body = ProcStmt::If {
            condition,
            then_stmt: Box::new(blocking(
                "result_o",
                LExpr::constant("1'b1"),
                "nested_predicate_type_boundary",
                4,
            )),
            else_stmt: None,
            location: loc("nested_predicate_type_boundary", 3),
        };
        let error = try_lower_process("nested_bad_guard", &body, &BTreeSet::new())
            .expect_err("an outer integral witness must not hide an invalid inner witness");
        assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
        assert!(error.to_string().contains(&inner_type.kind), "{error}");
    }
}

#[test]
fn ordered_blocking_substitution_cannot_inject_an_invalid_nested_guard_type() {
    let hidden_real = invalid_nested_predicate_types().remove(0);
    let body = ProcStmt::Block(vec![
        blocking(
            "temporary",
            LExpr::typed_var("real_input", hidden_real),
            "substituted_predicate_type_boundary",
            3,
        ),
        ProcStmt::If {
            condition: predicate(LExpr::var("temporary")),
            then_stmt: Box::new(blocking(
                "result_o",
                LExpr::constant("1'b1"),
                "substituted_predicate_type_boundary",
                5,
            )),
            else_stmt: None,
            location: loc("substituted_predicate_type_boundary", 4),
        },
    ]);
    let error = try_lower_process("substituted_bad_guard", &body, &BTreeSet::new())
        .expect_err("ordered blocking substitution must not bypass predicate type validation");
    assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
    assert!(error.to_string().contains("legacy untyped lvalue"));
}

#[test]
fn legacy_untyped_blocking_values_cannot_acquire_predicate_provenance() {
    for (name, injected) in [
        ("real", LExpr::constant("1.5")),
        ("string", LExpr::constant("\"text\"")),
        ("variable", LExpr::var("untyped_source")),
        ("integral", LExpr::constant("1'b1")),
    ] {
        let body = ProcStmt::Block(vec![
            blocking("temporary", injected, "untyped_predicate_injection", 3),
            ProcStmt::If {
                condition: predicate(LExpr::var("temporary")),
                then_stmt: Box::new(blocking(
                    "result_o",
                    LExpr::constant("1'b1"),
                    "untyped_predicate_injection",
                    5,
                )),
                else_stmt: None,
                location: loc("untyped_predicate_injection", 4),
            },
        ]);
        let error = try_lower_process(name, &body, &BTreeSet::new())
            .expect_err("legacy blocking replacement must not feed a predicate");
        assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
        assert!(
            error.to_string().contains("legacy untyped lvalue"),
            "{error}"
        );
    }
}

#[test]
fn typed_blocking_value_can_feed_a_predicate_with_erased_stable_guard_text() {
    let ty = predicate_type();
    let body = ProcStmt::Block(vec![
        ProcStmt::BlockingLValue {
            target: LValue::TypedVariable {
                name: "temporary".into(),
                ty: ty.clone(),
            },
            value: LExpr::typed_var("source_i", ty.clone()),
            location: loc("typed_predicate_substitution", 3),
        },
        ProcStmt::If {
            condition: LExpr::typed_var("temporary", ty),
            then_stmt: Box::new(blocking(
                "result_o",
                LExpr::constant("1'b1"),
                "typed_predicate_substitution",
                5,
            )),
            else_stmt: None,
            location: loc("typed_predicate_substitution", 4),
        },
    ]);
    let lowered = try_lower_process("typed_predicate_substitution", &body, &BTreeSet::new())
        .expect("typed destination and RHS establish predicate substitution provenance");
    assert_eq!(
        lowered.drivers[1].guard,
        "((|resize_unsigned<1>(source_i)) === 1'b1)"
    );
    assert!(!lowered.drivers[1].guard.contains("typed<"));
}

#[test]
fn typed_destination_recursively_rejects_an_invalid_nested_typed_rhs() {
    for invalid_type in invalid_nested_predicate_types() {
        let body = ProcStmt::BlockingLValue {
            target: LValue::TypedVariable {
                name: "temporary".into(),
                ty: predicate_type(),
            },
            value: predicate(LExpr::binary(
                "&&",
                LExpr::typed_var("hidden_bad_rhs", invalid_type.clone()),
                LExpr::constant("1'b1"),
            )),
            location: loc("typed_rhs_boundary", 3),
        };
        let error = try_lower_process("invalid_nested_typed_rhs", &body, &BTreeSet::new())
            .expect_err("typed destination conversion must recursively validate RHS witnesses");
        assert!(matches!(error, LoweringError::InvalidLvalue { .. }));
        assert!(error.to_string().contains(&invalid_type.kind), "{error}");
    }
}

#[test]
fn typed_assignment_cannot_launder_an_untyped_blocking_value_into_a_predicate() {
    for injected in [LExpr::var("raw_value"), LExpr::constant("1'b1")] {
        let ty = predicate_type();
        let body = ProcStmt::Block(vec![
            blocking("untyped_temporary", injected, "typed_rhs_laundering", 2),
            ProcStmt::BlockingLValue {
                target: LValue::TypedVariable {
                    name: "typed_temporary".into(),
                    ty: ty.clone(),
                },
                value: LExpr::typed_var("untyped_temporary", ty.clone()),
                location: loc("typed_rhs_laundering", 3),
            },
            ProcStmt::If {
                condition: LExpr::typed_var("typed_temporary", ty),
                then_stmt: Box::new(blocking(
                    "result_o",
                    LExpr::constant("1'b1"),
                    "typed_rhs_laundering",
                    5,
                )),
                else_stmt: None,
                location: loc("typed_rhs_laundering", 4),
            },
        ]);
        let error = try_lower_process("typed_rhs_laundering", &body, &BTreeSet::new())
            .expect_err("a typed assignment must not manufacture provenance for an untyped value");
        assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
        assert!(
            error.to_string().contains("legacy untyped lvalue"),
            "{error}"
        );
    }
}

#[test]
fn type_ir_integral_witness_preserves_v1_json_and_round_trips_false() {
    let integral = logic_vector(8, false);
    let integral_json = serde_json::to_string(&integral).expect("serialize integral type");
    assert!(!integral_json.contains("integral"), "{integral_json}");
    assert_eq!(
        serde_json::from_str::<TypeIr>(&integral_json).expect("deserialize integral type"),
        integral
    );

    let mut fixed_unpacked = logic_vector(32, false);
    fixed_unpacked.kind = "logic[31:0]$[0:7]".into();
    fixed_unpacked.integral = false;
    fixed_unpacked.unpacked_dimensions.push(BitRange {
        left: 0,
        right: 7,
        width: 8,
        direction: "upto".into(),
    });
    let fixed_unpacked_json =
        serde_json::to_string(&fixed_unpacked).expect("serialize fixed unpacked type");
    assert!(
        !fixed_unpacked_json.contains("integral"),
        "{fixed_unpacked_json}"
    );
    assert_eq!(
        serde_json::from_str::<TypeIr>(&fixed_unpacked_json)
            .expect("deserialize fixed unpacked type"),
        fixed_unpacked
    );

    let mut real = logic_vector(64, true);
    real.kind = "real".into();
    real.integral = false;
    real.four_state = false;
    real.packed_ranges.clear();
    let real_json = serde_json::to_string(&real).expect("serialize real type");
    assert!(real_json.contains("\"integral\":false"), "{real_json}");
    assert_eq!(
        serde_json::from_str::<TypeIr>(&real_json).expect("deserialize real type"),
        real
    );
}

#[test]
fn asynchronous_reset_wraps_and_preempts_the_clocked_next_equation() {
    let clocked = LExpr::ite(
        LExpr::var("enable_i"),
        LExpr::var("data_i"),
        LExpr::var("state_q"),
    );
    let reset = with_async_reset(
        clocked,
        predicate(predicate(LExpr::var("rst_ni")).not()),
        LExpr::constant("4'h0"),
    )
    .expect("typed integral reset predicate");

    assert_eq!(
        reset.to_string(),
        "ite(((|(!rst_ni)) === 1'b1), 4'h0, ite(enable_i, data_i, state_q))"
    );
}

#[test]
fn combinational_data_control_and_index_reads_remain_distinct() {
    let body = ProcStmt::Block(vec![
        blocking(
            "sum_o",
            LExpr::binary("+", LExpr::var("left_i"), LExpr::var("right_i")),
            "combinational_dependencies",
            9,
        ),
        ProcStmt::If {
            condition: predicate(LExpr::binary(
                "&&",
                predicate(LExpr::var("valid_i")),
                predicate(LExpr::var("select_i")),
            )),
            then_stmt: Box::new(blocking(
                "selected_o",
                LExpr::Index {
                    value: Box::new(LExpr::var("word_i")),
                    index: Box::new(LExpr::var("bit_index_i")),
                },
                "index_and_ranges",
                17,
            )),
            else_stmt: Some(Box::new(blocking(
                "selected_o",
                LExpr::Slice {
                    value: Box::new(LExpr::var("word_i")),
                    left: 15,
                    right: 8,
                },
                "index_and_ranges",
                18,
            ))),
            location: loc("control_dependencies", 12),
        },
    ]);
    let lowered = lower_process("mixed.comb", &body, &BTreeSet::new());

    for read in [
        "left_i",
        "right_i",
        "valid_i",
        "select_i",
        "word_i",
        "bit_index_i",
    ] {
        assert!(
            lowered.reads.contains(read),
            "missing data/read fact {read}"
        );
    }
    assert_eq!(
        lowered.control_reads,
        BTreeSet::from(["select_i".into(), "valid_i".into()])
    );
    assert_eq!(lowered.index_reads, BTreeSet::from(["bit_index_i".into()]));
    assert!(
        lowered.combinational_values["sum_o"]
            .to_string()
            .contains("left_i + right_i")
    );
    assert!(
        lowered.combinational_values["selected_o"]
            .to_string()
            .contains("word_i[15:8]")
    );
}

#[test]
fn unsupported_statement_havocs_only_the_bounded_may_write_set() {
    let body = ProcStmt::Unsupported {
        construct: "fork_join".into(),
        may_read: vec!["a".into(), "b".into()],
        may_write: vec!["q".into()],
        location: loc("unsupported_constructs", 13),
    };
    let lowered = lower_process("unsupported.ff", &body, &states(&["q", "untouched_q"]));

    assert_eq!(lowered.unsupported.len(), 1);
    assert_eq!(lowered.unsupported[0].affected_symbols, ["q"]);
    assert_eq!(
        lowered.unsupported[0].policy,
        "fail_closed_or_havoc_affected_targets"
    );
    assert!(lowered.next_state["q"].to_string().contains("nondet"));
    assert_eq!(lowered.next_state["untouched_q"].to_string(), "untouched_q");
    assert_eq!(
        lowered.reads,
        BTreeSet::from(["$nondet".into(), "a".into(), "b".into()])
    );
    assert_eq!(lowered.writes, BTreeSet::from(["q".into()]));
    assert_eq!(lowered.drivers[0].kind, "conservative_havoc");
}

#[test]
fn nba_region_commit_precedes_blocking_result_in_either_textual_order() {
    for (name, body) in [
        (
            "nba_then_blocking",
            ProcStmt::Block(vec![
                nonblocking("q", LExpr::constant("1"), "mixed_regions", 10),
                blocking("q", LExpr::constant("2"), "mixed_regions", 11),
            ]),
        ),
        (
            "blocking_then_nba",
            ProcStmt::Block(vec![
                blocking("q", LExpr::constant("2"), "mixed_regions", 20),
                nonblocking("q", LExpr::constant("1"), "mixed_regions", 21),
            ]),
        ),
    ] {
        let lowered = lower_process(name, &body, &states(&["q"]));
        assert_eq!(lowered.next_state["q"].to_string(), "1", "{name}");
    }
}

#[test]
fn nba_rhs_samples_preceding_blocking_environment_but_not_queued_nba_values() {
    let body = ProcStmt::Block(vec![
        blocking("tmp", LExpr::var("a"), "mixed_regions", 30),
        nonblocking("q", LExpr::var("tmp"), "mixed_regions", 31),
        nonblocking("tmp_q", LExpr::var("q"), "mixed_regions", 32),
    ]);
    let lowered = lower_process("sample_regions", &body, &states(&["q", "tmp_q"]));
    assert_eq!(lowered.next_state["q"].to_string(), "a");
    assert_eq!(lowered.next_state["tmp_q"].to_string(), "q");
}

#[test]
fn unsupported_taint_propagates_to_later_reads_and_nonstate_outputs() {
    let body = ProcStmt::Block(vec![
        blocking("tmp", LExpr::var("a"), "unsupported_constructs", 30),
        ProcStmt::Unsupported {
            construct: "opaque_task".into(),
            may_read: vec!["hidden_input".into()],
            may_write: vec!["tmp".into(), "comb_o".into()],
            location: loc("unsupported_constructs", 31),
        },
        nonblocking("q", LExpr::var("tmp"), "unsupported_constructs", 32),
    ]);
    let lowered = try_lower_process("taint", &body, &states(&["q"])).expect("bounded havoc");
    assert!(lowered.next_state["q"].to_string().contains("nondet"));
    assert!(
        lowered.combinational_values["comb_o"]
            .to_string()
            .contains("nondet")
    );
    assert!(lowered.reads.contains("hidden_input"));

    let unbounded = ProcStmt::Unsupported {
        construct: "unknown_call".into(),
        may_read: vec![],
        may_write: vec![],
        location: loc("unsupported_constructs", 40),
    };
    assert!(try_lower_process("unbounded", &unbounded, &states(&["q"])).is_err());
}

fn logic_vector(width: u64, signed: bool) -> TypeIr {
    TypeIr {
        kind: "logic_vector".into(),
        integral: true,
        width,
        signed,
        four_state: true,
        packed_ranges: vec![BitRange {
            left: width.saturating_sub(1) as i64,
            right: 0,
            width,
            direction: "downto".into(),
        }],
        unpacked_dimensions: vec![],
    }
}

#[test]
fn partial_nba_preserves_unselected_bits_but_dynamic_write_index_fails_closed() {
    let dynamic = ProcStmt::NonblockingLValue {
        target: LValue::Bit {
            base: "bits_q".into(),
            base_type: logic_vector(16, false),
            index: LExpr::var("idx"),
        },
        value: LExpr::typed_var("write_value", logic_vector(1, false)),
        location: loc("index_and_ranges", 31),
    };
    assert!(try_lower_process("dynamic_lhs", &dynamic, &states(&["bits_q"])).is_err());

    let body = ProcStmt::NonblockingLValue {
        target: LValue::Bit {
            base: "bits_q".into(),
            base_type: logic_vector(16, false),
            index: LExpr::constant("15"),
        },
        value: LExpr::typed_var("write_value", logic_vector(1, false)),
        location: loc("index_and_ranges", 31),
    };
    let lowered = lower_process("static_lhs", &body, &states(&["bits_q"]));
    let equation = lowered.next_state["bits_q"].to_string();
    assert!(
        equation.contains("update_bit<16,15:0>(bits_q, 15"),
        "{equation}"
    );
    assert!(equation.contains("resize_unsigned<1>(typed<1,unsigned>(write_value))"));
    assert!(lowered.reads.contains("bits_q"));
    assert_eq!(lowered.drivers[0].lhs, "bits_q[15]");
    assert!(lowered.drivers[0].rhs_symbols.contains(&"bits_q".into()));

    for rejected_index in [
        LExpr::constant("16"),
        LExpr::constant("4'bx"),
        LExpr::constant("4'shf"),
        LExpr::constant("1'b10"),
    ] {
        let rejected = ProcStmt::NonblockingLValue {
            target: LValue::Bit {
                base: "bits_q".into(),
                base_type: logic_vector(16, false),
                index: rejected_index,
            },
            value: LExpr::typed_var("write_value", logic_vector(1, false)),
            location: loc("index_and_ranges", 32),
        };
        assert!(try_lower_process("invalid_static_lhs", &rejected, &states(&["bits_q"])).is_err());
    }
}

#[test]
fn indexed_part_select_keeps_direction_width_and_assignment_conversion() {
    let body = ProcStmt::NonblockingLValue {
        target: LValue::IndexedSlice {
            base: "word_q".into(),
            base_type: logic_vector(32, false),
            index: LExpr::constant("31"),
            width: 8,
            direction: IndexedDirection::Down,
        },
        value: LExpr::typed_var("byte_i", logic_vector(8, false)),
        location: loc("index_and_ranges", 50),
    };
    let lowered = lower_process("indexed_lhs", &body, &states(&["word_q"]));
    let equation = lowered.next_state["word_q"].to_string();
    assert!(equation.contains("31 -: 8"), "{equation}");
    assert!(
        equation.contains("resize_unsigned<8>(typed<8,unsigned>(byte_i))"),
        "{equation}"
    );

    let invalid = ProcStmt::NonblockingLValue {
        target: LValue::IndexedSlice {
            base: "word_q".into(),
            base_type: logic_vector(4, false),
            index: LExpr::constant("0"),
            width: 8,
            direction: IndexedDirection::Up,
        },
        value: LExpr::constant("0"),
        location: loc("index_and_ranges", 51),
    };
    assert!(try_lower_process("invalid_lhs", &invalid, &states(&["word_q"])).is_err());

    for (index, direction) in [
        (LExpr::var("base_i"), IndexedDirection::Down),
        (LExpr::constant("3"), IndexedDirection::Down),
        (LExpr::constant("28"), IndexedDirection::Up),
    ] {
        let rejected = ProcStmt::NonblockingLValue {
            target: LValue::IndexedSlice {
                base: "word_q".into(),
                base_type: logic_vector(32, false),
                index,
                width: 8,
                direction,
            },
            value: LExpr::typed_var("byte_i", logic_vector(8, false)),
            location: loc("index_and_ranges", 52),
        };
        assert!(try_lower_process("invalid_indexed_lhs", &rejected, &states(&["word_q"])).is_err());
    }
}

#[test]
fn signed_extension_uses_rhs_type_and_nonzero_declared_ranges_are_preserved() {
    let mut destination = logic_vector(8, false);
    destination.packed_ranges[0] = BitRange {
        left: 15,
        right: 8,
        width: 8,
        direction: "downto".into(),
    };
    let signed_nibble = logic_vector(4, true);
    let body = ProcStmt::NonblockingLValue {
        target: LValue::Slice {
            base: "word_q".into(),
            base_type: destination,
            left: 15,
            right: 12,
        },
        value: LExpr::typed_var("signed_nibble", signed_nibble),
        location: loc("index_and_ranges", 60),
    };
    let lowered = lower_process("declared_range", &body, &states(&["word_q"]));
    let equation = lowered.next_state["word_q"].to_string();
    assert!(equation.contains("update_slice<8,15:8>"), "{equation}");
    assert!(equation.contains("resize_signed<4>"), "{equation}");

    let mut ascending = logic_vector(8, false);
    ascending.packed_ranges[0] = BitRange {
        left: 0,
        right: 7,
        width: 8,
        direction: "upto".into(),
    };
    let bit = ProcStmt::NonblockingLValue {
        target: LValue::Bit {
            base: "ascending_q".into(),
            base_type: ascending,
            index: LExpr::constant("7"),
        },
        value: LExpr::typed_constant("1'b1", logic_vector(1, false)),
        location: loc("index_and_ranges", 61),
    };
    let lowered = lower_process("ascending_range", &bit, &states(&["ascending_q"]));
    assert!(
        lowered.next_state["ascending_q"]
            .to_string()
            .contains("update_bit<8,0:7>")
    );
}

#[test]
fn every_trigger_executes_reset_level_priority_and_nontriggered_domains_hold() {
    let expected = "ite(((|(!rst_n)) === 1'b1), 0, d)";
    for event in [ProcessEventKind::Clock, ProcessEventKind::AsynchronousReset] {
        let step = process_event_step(
            event,
            LExpr::var("q"),
            LExpr::var("d"),
            predicate(predicate(LExpr::var("rst_n")).not()),
            LExpr::constant("0"),
        )
        .expect("typed integral reset predicate");
        assert_eq!(step.to_string(), expected);
    }
    assert_eq!(
        process_event_step(
            ProcessEventKind::NotTriggered,
            LExpr::var("q"),
            LExpr::var("d"),
            predicate(predicate(LExpr::var("rst_n")).not()),
            LExpr::constant("0"),
        )
        .expect("nontriggered event step")
        .to_string(),
        "q"
    );
}

#[test]
fn public_async_reset_truth_conversion_rejects_untyped_and_real_predicates() {
    for reset_active in [
        LExpr::constant("1.5"),
        LExpr::typed(
            LExpr::constant("1.5"),
            TypeIr {
                kind: "real".into(),
                integral: false,
                width: 64,
                signed: true,
                four_state: false,
                packed_ranges: vec![],
                unpacked_dimensions: vec![],
            },
        ),
    ] {
        let error = with_async_reset(
            LExpr::var("normal_next"),
            reset_active,
            LExpr::constant("0"),
        )
        .expect_err("public reset helper must validate predicate type");
        assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
    }
}

#[test]
fn outer_integral_reset_witness_does_not_reclassify_real_string_or_unknown_values() {
    for (name, invalid_value) in [
        ("real", LExpr::constant("1.5")),
        ("string", LExpr::constant("\"reset\"")),
        ("unrecognized", LExpr::constant("not_a_literal")),
        (
            "unknown",
            LExpr::Unknown {
                reason: "tainted reset".into(),
            },
        ),
    ] {
        let reset_active = predicate(invalid_value);
        for event in [ProcessEventKind::Clock, ProcessEventKind::AsynchronousReset] {
            let error = process_event_step(
                event,
                LExpr::var("q"),
                LExpr::var("normal_next"),
                reset_active.clone(),
                LExpr::constant("0"),
            )
            .expect_err("triggered reset evaluation must reject a falsely integral outer witness");
            assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
            assert!(
                error.to_string().contains("literal")
                    || error.to_string().contains("unknown predicate value"),
                "{name}: {error}"
            );
        }
        assert_eq!(
            process_event_step(
                ProcessEventKind::NotTriggered,
                LExpr::var("q"),
                LExpr::var("normal_next"),
                reset_active,
                LExpr::constant("0"),
            )
            .expect("nontriggered event must hold without evaluating reset")
            .to_string(),
            "q"
        );
    }
}

#[test]
fn four_state_integral_reset_literals_retain_x_z_truth_semantics() {
    for literal in ["1'bx", "1'bz", "'x", "'z"] {
        let step = process_event_step(
            ProcessEventKind::Clock,
            LExpr::var("q"),
            LExpr::var("normal_next"),
            predicate(LExpr::constant(literal)),
            LExpr::constant("0"),
        )
        .expect("four-state integral literal belongs to the predicate subset");
        assert_eq!(
            step.to_string(),
            format!("ite(((|{literal}) === 1'b1), 0, normal_next)")
        );
        assert!(!step.to_string().contains("typed<"));
    }
}

#[test]
fn outer_integral_async_reset_cannot_hide_an_invalid_nested_type_witness() {
    for inner_type in invalid_nested_predicate_types() {
        let reset_active =
            predicate(LExpr::typed_var("hidden_bad_reset", inner_type.clone()).not());
        let error = with_async_reset(
            LExpr::var("normal_next"),
            reset_active.clone(),
            LExpr::constant("0"),
        )
        .expect_err("an outer integral reset witness must not hide an invalid inner witness");
        assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
        assert!(error.to_string().contains(&inner_type.kind), "{error}");

        for event in [ProcessEventKind::Clock, ProcessEventKind::AsynchronousReset] {
            let error = process_event_step(
                event,
                LExpr::var("q"),
                LExpr::var("normal_next"),
                reset_active.clone(),
                LExpr::constant("0"),
            )
            .expect_err("every triggered process event must validate the reset level predicate");
            assert!(matches!(error, LoweringError::InvalidPredicateType { .. }));
            assert!(error.to_string().contains(&inner_type.kind), "{error}");
        }

        assert_eq!(
            process_event_step(
                ProcessEventKind::NotTriggered,
                LExpr::var("q"),
                LExpr::var("normal_next"),
                reset_active,
                LExpr::constant("0"),
            )
            .expect("a nontriggered domain holds without evaluating its reset predicate")
            .to_string(),
            "q"
        );
    }
}

#[test]
fn source_driver_correspondence_binds_exact_facts_and_rejects_drift() {
    let body = nonblocking("q", LExpr::var("d"), "source_binding", 7);
    let lowered = lower_process("top.p", &body, &states(&["q"]));
    let source = DriverIr {
        source_fact_id: "fact.top.p.0".into(),
        target: "top.q".into(),
        lhs: "q".into(),
        lhs_symbols: vec!["top.q".into()],
        procedure: "top.p".into(),
        kind: "nonblocking".into(),
        guard: "true".into(),
        value: "d".into(),
        rhs_type: None,
        rhs_symbols: vec!["top.d".into()],
        control_symbols: vec![],
        index_symbols: vec![],
        priority: 0,
        location: loc("source_binding", 7),
        supported: true,
    };
    let bindings = DriverBindingContext {
        source_fact_ids: vec![source.source_fact_id.clone()],
        semantic_symbols: BTreeMap::from([
            ("q".into(), "top.q".into()),
            ("d".into(), "top.d".into()),
        ]),
    };
    let binding =
        validate_driver_correspondence(&[source.clone()], &lowered, &bindings).expect("binding");
    assert_eq!(binding.source_fact_ids, ["fact.top.p.0"]);

    let mut drifted = source;
    drifted.value = "other".into();
    assert!(validate_driver_correspondence(&[drifted], &lowered, &bindings).is_err());
}

#[test]
fn source_correspondence_accepts_actual_slang_driver_facts() {
    let source_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/nba_old_state.sv");
    let request = CompileRequest::new(
        vec![source_path.to_string_lossy().into_owned()],
        vec!["nba_old_state".into()],
    );
    let frontend = ffi::compile(&request).expect("Slang facade");
    assert!(frontend.ok && frontend.complete, "{frontend:#?}");
    let procedure = frontend
        .procedures
        .iter()
        .find(|procedure| {
            frontend
                .assignments
                .iter()
                .any(|assignment| assignment.owner == procedure.id)
        })
        .expect("fixture procedure");
    let mut drivers = frontend
        .assignments
        .iter()
        .filter(|assignment| assignment.owner == procedure.id)
        .map(|assignment| DriverIr {
            source_fact_id: format!("{}.assignment{}", assignment.owner, assignment.ordinal),
            target: assignment.lhs_symbols[0].clone(),
            lhs: assignment.lhs_text.clone(),
            lhs_symbols: assignment.lhs_symbols.clone(),
            procedure: assignment.owner.clone(),
            kind: assignment.kind.clone(),
            guard: assignment.control_guard.clone(),
            value: assignment.rhs_text.clone(),
            rhs_type: Some(TypeIr {
                kind: assignment.rhs_type_text.clone(),
                integral: assignment.rhs_is_integral,
                width: assignment.rhs_bit_width,
                signed: assignment.rhs_is_signed,
                four_state: assignment.rhs_is_four_state,
                packed_ranges: assignment
                    .rhs_packed_ranges
                    .iter()
                    .map(|range| BitRange {
                        left: range.left,
                        right: range.right,
                        width: range.width,
                        direction: range.direction.clone(),
                    })
                    .collect(),
                unpacked_dimensions: assignment
                    .rhs_unpacked_ranges
                    .iter()
                    .map(|range| BitRange {
                        left: range.left,
                        right: range.right,
                        width: range.width,
                        direction: range.direction.clone(),
                    })
                    .collect(),
            }),
            rhs_symbols: assignment.rhs_symbols.clone(),
            control_symbols: frontend
                .read_write
                .iter()
                .filter(|access| {
                    access.owner == assignment.owner
                        && access.assignment_ordinal == assignment.ordinal
                        && access.role == "control"
                })
                .map(|access| access.symbol_path.clone())
                .collect(),
            index_symbols: assignment.index_symbols.clone(),
            priority: assignment.ordinal,
            location: SourceLocation {
                file: "tests/fixtures/nba_old_state.sv".into(),
                line: assignment.location.start_line,
                column: assignment.location.start_column,
            },
            supported: assignment.supported,
        })
        .collect::<Vec<_>>();
    drivers.sort_by_key(|driver| driver.priority);
    let typed_rhs = |priority: usize, expression: LExpr| {
        LExpr::typed(
            expression,
            drivers[priority].rhs_type.clone().expect("Slang RHS type"),
        )
    };
    let body = ProcStmt::If {
        condition: predicate(predicate(LExpr::var("rst_ni")).not()),
        then_stmt: Box::new(ProcStmt::Block(vec![
            ProcStmt::Nonblocking {
                target: "first_q".into(),
                value: typed_rhs(0, LExpr::constant("'0")),
                location: drivers[0].location.clone(),
            },
            ProcStmt::Nonblocking {
                target: "second_q".into(),
                value: typed_rhs(1, LExpr::constant("'0")),
                location: drivers[1].location.clone(),
            },
        ])),
        else_stmt: Some(Box::new(ProcStmt::Block(vec![
            ProcStmt::Nonblocking {
                target: "first_q".into(),
                value: typed_rhs(2, LExpr::var("data_i")),
                location: drivers[2].location.clone(),
            },
            ProcStmt::Nonblocking {
                target: "second_q".into(),
                value: typed_rhs(3, LExpr::var("first_q")),
                location: drivers[3].location.clone(),
            },
        ]))),
        location: loc("nba_old_state", 13),
    };
    let lowered = lower_process(
        procedure.id.clone(),
        &body,
        &states(&["first_q", "second_q"]),
    );
    let exact_path = |leaf: &str| {
        let paths = drivers
            .iter()
            .flat_map(|driver| {
                driver
                    .lhs_symbols
                    .iter()
                    .chain(&driver.rhs_symbols)
                    .chain(&driver.control_symbols)
                    .chain(&driver.index_symbols)
            })
            .filter(|path| path.rsplit('.').next() == Some(leaf))
            .cloned()
            .collect::<BTreeSet<_>>();
        assert_eq!(paths.len(), 1, "exact paths for {leaf}: {paths:?}");
        paths.into_iter().next().unwrap()
    };
    let bindings = DriverBindingContext {
        source_fact_ids: drivers
            .iter()
            .map(|driver| driver.source_fact_id.clone())
            .collect(),
        semantic_symbols: ["first_q", "second_q", "data_i", "rst_ni"]
            .into_iter()
            .map(|leaf| (leaf.into(), exact_path(leaf)))
            .collect(),
    };
    let binding = validate_driver_correspondence(&drivers, &lowered, &bindings)
        .expect("actual Slang source binding");
    assert_eq!(binding.statement_count, 4);
    assert_eq!(binding.source_fact_ids.len(), 4);

    let rejects = |mutated: Vec<DriverIr>| {
        assert!(validate_driver_correspondence(&mutated, &lowered, &bindings).is_err())
    };
    let mut shadowed = drivers.clone();
    shadowed[0].target = "shadow.first_q".into();
    shadowed[0].lhs_symbols = vec!["shadow.first_q".into()];
    rejects(shadowed);

    let mut type_drift = drivers.clone();
    type_drift[2].rhs_type.as_mut().unwrap().signed ^= true;
    rejects(type_drift);

    let mut role_drift = drivers.clone();
    let moved = role_drift[2].rhs_symbols.remove(0);
    role_drift[2].control_symbols.push(moved);
    rejects(role_drift);

    let mut index_drift = drivers.clone();
    index_drift[2].index_symbols.push(exact_path("data_i"));
    rejects(index_drift);

    let mut location_drift = drivers.clone();
    location_drift[2].location.column += 1;
    rejects(location_drift);

    let mut line_drift = drivers.clone();
    line_drift[2].location.line += 1;
    rejects(line_drift);

    let mut file_drift = drivers.clone();
    file_drift[2].location.file = "tests/fixtures/shadow/nba_old_state.sv".into();
    rejects(file_drift);

    let mut identity_drift = drivers.clone();
    identity_drift[2].source_fact_id.push_str(".shadow");
    rejects(identity_drift);

    let mut ambiguous_bindings = bindings.clone();
    ambiguous_bindings.semantic_symbols.insert(
        "shadow_first_q".into(),
        ambiguous_bindings.semantic_symbols["first_q"].clone(),
    );
    assert!(validate_driver_correspondence(&drivers, &lowered, &ambiguous_bindings).is_err());
}
