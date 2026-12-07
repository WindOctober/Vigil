//! Direct write-set analysis: storage targets, nested effects and control-flow traversal.
//! These tests check analysis behavior, not RTL execution or node allocation order.
use vigil::vir::*;

fn integral(width: u32, signed: bool, four_state: bool) -> VirType {
    VirType::Integral {
        width: BitWidth::new(width).unwrap(),
        signed,
        four_state,
    }
}
fn word() -> VirType {
    integral(8, false, true)
}
fn bit() -> VirType {
    integral(1, false, true)
}
fn constant(d: &mut Design, value: u64, width: u32) -> ExprId {
    let mut bits = BitVector::zero(BitWidth::new(width).unwrap());
    bits.value[0] = value;
    d.add_expr(Expr::constant(bits, false, false))
}
fn signal(d: &mut Design, scope: ScopeId, name: &str, ty: VirType) -> SignalId {
    d.add_signal(Signal {
        id: SignalId(0),
        name: name.into(),
        scope,
        ty,
        kind: SignalKind::State,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    })
}
fn root_signal(d: &mut Design, name: &str, ty: VirType) -> (SignalId, ExprId) {
    let id = signal(d, ScopeId::ROOT, name, ty.clone());
    (id, d.add_expr(Expr::new(ExprKind::Signal(id), ty)))
}
fn bit_signal(d: &mut Design, name: &str) -> (SignalId, ExprId) {
    root_signal(d, name, bit())
}
fn assign(d: &mut Design, target: LValue, value: ExprId) -> ExprId {
    d.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target,
            value,
            kind: AssignmentKind::Blocking,
            compound: false,
            timing: None,
        }),
        d.expression(value).ty.clone(),
    ))
}
fn assign_stmt(d: &mut Design, target: LValue, value: ExprId) -> StatementId {
    let expression = assign(d, target, value);
    d.add_statement(Statement::Expression(expression))
}
fn timing(d: &mut Design, kind: TimingControlKind) -> TimingId {
    d.add_timing(TimingControl { kind, source: None })
}
fn process(kind: ProcessKind, body: StatementId) -> Process {
    Process {
        id: ProcessId(0),
        scope: ScopeId::ROOT,
        kind,
        body,
        source: None,
    }
}
fn writes(d: &Design, scope: ScopeId, body: StatementId) -> Vec<SignalId> {
    Process {
        scope,
        ..process(ProcessKind::Initial, body)
    }
    .direct_writes(d)
}

#[test]
fn nested_selected_and_concatenated_lvalues_collect_storage_not_indices() {
    let mut design = Design::new("writes");
    let (mem, _) = root_signal(
        &mut design,
        "mem",
        VirType::FixedArray {
            element: Box::new(integral(8, false, true)),
            range: IndexRange {
                left: 0,
                right: 255,
            },
        },
    );
    let (out, _) = root_signal(&mut design, "out", integral(4, false, true));
    let (_, address) = root_signal(&mut design, "address", integral(8, false, false));
    let (_, base) = root_signal(&mut design, "base", integral(32, true, false));
    let width = constant(&mut design, 4, 32);
    let rhs = constant(&mut design, 0, 12);
    let element = LValue::ElementSelect {
        value: Box::new(LValue::Signal(mem)),
        index: address,
    };
    let target = LValue::Concat(vec![
        LValue::RangeSelect {
            value: Box::new(element.clone()),
            selection: RangeSelection {
                kind: RangeSelectionKind::IndexedUp,
                left: base,
                right: width,
            },
        },
        LValue::Signal(out),
        LValue::RangeSelect {
            value: Box::new(element),
            selection: RangeSelection {
                kind: RangeSelectionKind::IndexedDown,
                left: base,
                right: width,
            },
        },
    ]);
    let body_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target,
            value: rhs,
            kind: AssignmentKind::Blocking,
            timing: None,
            compound: false,
        }),
        design.expression(rhs).ty.clone(),
    ));
    let body = design.add_statement(Statement::Expression(body_expr));
    let process = Process {
        id: ProcessId(0),
        scope: vigil::vir::ScopeId::ROOT,
        kind: ProcessKind::AlwaysComb,
        body,
        source: None,
    };
    assert_eq!(process.direct_writes(&design), vec![mem, out]);
}

#[test]
fn direct_writes_find_nested_assignments_without_importing_drivers_or_callee_effects() {
    let mut design = Design::new("nested_assignments");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let mut signals = Vec::new();
    for name in ["a", "b", "index", "mem", "driven", "output_actual"] {
        let ty = if name == "mem" {
            VirType::FixedArray {
                element: Box::new(word()),
                range: IndexRange {
                    left: 0,
                    right: 255,
                },
            }
        } else {
            word()
        };
        signals.push(design.add_signal(Signal {
            id: SignalId(0),
            name: name.into(),
            scope,
            ty,
            kind: SignalKind::State,
            storage: SignalStorage::Variable {
                initializer: None,
                is_const: false,
            },
            source: None,
        }));
    }
    let zero = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(8).unwrap()),
        false,
        true,
    ));
    let inner = assign(&mut design, LValue::Signal(signals[1]), zero);
    let outer = assign(&mut design, LValue::Signal(signals[0]), inner);
    let driven = assign(&mut design, LValue::Signal(signals[4]), zero);
    design.add_continuous_assign(ContinuousAssign {
        id: ContinuousAssignId(0),
        scope,
        assignment: driven,
        delay: None,
        strength: None,
        source: None,
    });

    let function = design.add_function(scope, "f", word(), VariableLifetime::Automatic);
    let function_scope = design.function(function).scope;
    let argument = design.add_variable(Variable {
        id: VariableId(0),
        name: "input_value".into(),
        scope: function_scope,
        ty: word(),
        lifetime: VariableLifetime::Automatic,
        is_const: false,
        initializer: None,
        source: None,
    });
    let output = design.add_variable(Variable {
        id: VariableId(0),
        name: "output_value".into(),
        scope: function_scope,
        ty: word(),
        lifetime: VariableLifetime::Automatic,
        is_const: false,
        initializer: None,
        source: None,
    });
    design.set_function_arguments(
        function,
        vec![
            FormalArgument {
                variable: argument,
                direction: ArgumentDirection::Input,
                default: None,
            },
            FormalArgument {
                variable: output,
                direction: ArgumentDirection::Output,
                default: None,
            },
        ],
    );
    let call = design.add_expr(Expr::new(
        ExprKind::Call {
            function,
            arguments: vec![
                CallArgument::Input(outer),
                CallArgument::Output(Some(LValue::Signal(signals[5]))),
            ],
        },
        word(),
    ));
    let local = design.add_variable(Variable {
        id: VariableId(0),
        name: "local".into(),
        scope: function_scope,
        ty: word(),
        lifetime: VariableLifetime::Automatic,
        is_const: false,
        initializer: Some(outer),
        source: None,
    });
    let empty = design.add_statement(Statement::Empty);
    let delay = design.add_timing(TimingControl {
        kind: TimingControlKind::Delay(outer),
        source: None,
    });
    for statement in [
        Statement::Expression(call),
        Statement::Return(Some(outer)),
        Statement::VariableDecl(local),
        Statement::If {
            check: UniquePriorityCheck::None,
            condition: outer,
            then_branch: empty,
            else_branch: None,
        },
        Statement::Timed {
            timing: delay,
            statement: empty,
        },
    ] {
        let body = design.add_statement(statement);
        let process = Process {
            id: ProcessId(0),
            scope,
            kind: ProcessKind::Initial,
            body,
            source: None,
        };
        assert_eq!(process.direct_writes(&design), signals[..2]);
    }

    let index = assign(&mut design, LValue::Signal(signals[2]), zero);
    let selected = assign(
        &mut design,
        LValue::ElementSelect {
            value: Box::new(LValue::Signal(signals[3])),
            index,
        },
        outer,
    );
    let body = design.add_statement(Statement::Expression(selected));
    let process = Process {
        id: ProcessId(0),
        scope,
        kind: ProcessKind::Initial,
        body,
        source: None,
    };
    assert_eq!(process.direct_writes(&design), signals[..4]);
}

#[test]
fn direct_writes_collect_compound_signal_targets_but_exclude_function_storage() {
    let mut design = Design::new("compound");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let q = design.add_signal(Signal {
        id: SignalId(0),
        name: "q".into(),
        scope,
        ty: word(),
        kind: SignalKind::State,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    });
    let function = design.add_function(scope, "step", word(), VariableLifetime::Automatic);
    let function_scope = design.function(function).scope;
    let next = design.add_variable(Variable {
        id: VariableId(0),
        name: "next".into(),
        scope: function_scope,
        ty: word(),
        lifetime: VariableLifetime::Automatic,
        is_const: false,
        initializer: None,
        source: None,
    });
    let value = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(8).unwrap()),
        false,
        true,
    ));
    let xor_old = |design: &mut Design, right| {
        let left = design.add_expr(Expr::new(ExprKind::LValueReference, word()));
        design.add_expr(Expr::new(
            ExprKind::Binary {
                op: BinaryOp::BitXor,
                left,
                right,
            },
            word(),
        ))
    };
    let value = xor_old(&mut design, value);
    let update_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Variable(next),
            value,
            kind: AssignmentKind::Blocking,
            compound: true,
            timing: None,
        }),
        design.expression(value).ty.clone(),
    ));
    let update = design.add_statement(Statement::Expression(update_expr));
    let returned = design.add_expr(Expr::new(ExprKind::Variable(next), word()));
    let return_stmt = design.add_statement(Statement::Return(Some(returned)));
    let decl = design.add_statement(Statement::VariableDecl(next));
    let body = design.add_statement(Statement::Block {
        kind: StatementBlockKind::Sequential,
        scope: Some(function_scope),
        statements: vec![decl, update, return_stmt],
    });
    design.set_function_body(function, body);
    let call = design.add_expr(Expr::new(
        ExprKind::Call {
            function,
            arguments: Vec::new(),
        },
        word(),
    ));
    let call = xor_old(&mut design, call);
    let direct_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(q),
            value: call,
            kind: AssignmentKind::Blocking,
            compound: true,
            timing: None,
        }),
        design.expression(call).ty.clone(),
    ));
    let direct = design.add_statement(Statement::Expression(direct_expr));
    let process = Process {
        id: ProcessId(0),
        scope,
        kind: ProcessKind::Initial,
        body: direct,
        source: None,
    };
    assert_eq!(process.direct_writes(&design), vec![q]);

    // Calls may write module signals, but direct_writes deliberately does not summarize them.
    let hidden_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(q),
            value,
            kind: AssignmentKind::Blocking,
            timing: None,
            compound: false,
        }),
        design.expression(value).ty.clone(),
    ));
    let hidden = design.add_statement(Statement::Expression(hidden_expr));
    let body = design.add_statement(Statement::Block {
        kind: StatementBlockKind::Sequential,
        scope: Some(function_scope),
        statements: vec![decl, update, hidden, return_stmt],
    });
    design.set_function_body(function, body);
    let call_stmt = design.add_statement(Statement::Expression(call));
    let process = Process {
        body: call_stmt,
        ..process
    };
    assert!(process.direct_writes(&design).is_empty());
}

#[test]
fn write_collection_traverses_timed_statements_and_deduplicates_targets() {
    let mut design = Design::new("multiple_waits");
    let (_, clk_a) = bit_signal(&mut design, "clk_a");
    let (_, clk_b) = bit_signal(&mut design, "clk_b");
    let (q, value) = bit_signal(&mut design, "q");
    let mut statements = Vec::new();
    for clock in [clk_a, clk_b] {
        let event = timing(
            &mut design,
            TimingControlKind::SignalEvent {
                edge: EdgeKind::PosEdge,
                expression: clock,
                iff: None,
            },
        );
        let update_expr = design.add_expr(Expr::new(
            ExprKind::Assignment(AssignmentExpr {
                target: LValue::Signal(q),
                value,
                kind: AssignmentKind::Blocking,
                timing: None,
                compound: false,
            }),
            design.expression(value).ty.clone(),
        ));
        let update = design.add_statement(Statement::Expression(update_expr));
        statements.push(design.add_statement(Statement::Timed {
            timing: event,
            statement: update,
        }));
    }
    let body = design.add_statement(Statement::Block {
        scope: None,
        kind: StatementBlockKind::Sequential,
        statements,
    });
    let initial = process(ProcessKind::Initial, body);
    assert_eq!(initial.direct_writes(&design), vec![q]);
}

#[test]
fn write_collection_traverses_waits_branches_and_parallel_blocks() {
    let mut design = Design::new("waits");
    let (a, condition) = bit_signal(&mut design, "a");
    let (b, other) = bit_signal(&mut design, "b");
    let assign_a_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(a),
            value: other,
            kind: AssignmentKind::Blocking,
            timing: None,
            compound: false,
        }),
        design.expression(other).ty.clone(),
    ));
    let assign_a = design.add_statement(Statement::Expression(assign_a_expr));
    let assign_b_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(b),
            value: condition,
            kind: AssignmentKind::Blocking,
            timing: None,
            compound: false,
        }),
        design.expression(condition).ty.clone(),
    ));
    let assign_b = design.add_statement(Statement::Expression(assign_b_expr));
    let wait = design.add_statement(Statement::Wait {
        condition,
        statement: assign_a,
    });
    let order = design.add_statement(Statement::WaitOrder {
        events: vec![condition, other],
        pass: Some(wait),
        fail: Some(assign_b),
    });
    let trigger = design.add_statement(Statement::EventTrigger {
        target: condition,
        nonblocking: true,
        timing: None,
    });
    let wait_fork = design.add_statement(Statement::WaitFork);
    let disable = design.add_statement(Statement::DisableFork);
    for kind in [
        StatementBlockKind::Sequential,
        StatementBlockKind::JoinAll,
        StatementBlockKind::JoinAny,
        StatementBlockKind::JoinNone,
    ] {
        let body = design.add_statement(Statement::Block {
            scope: None,
            kind,
            statements: vec![order, trigger, wait_fork, disable],
        });
        assert_eq!(
            process(ProcessKind::Initial, body).direct_writes(&design),
            vec![a, b]
        );
    }
}

#[test]
fn qualified_wildcard_cases_visit_every_branch_without_writing_read_selectors() {
    let mut design = Design::new("qualified_cases");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let selector = signal(&mut design, scope, "selector", word());
    let index = signal(&mut design, scope, "index", word());
    let a = signal(&mut design, scope, "a", word());
    let b = signal(&mut design, scope, "b", word());
    let c = signal(&mut design, scope, "c", word());
    let d = signal(&mut design, scope, "d", word());
    let fallback = signal(&mut design, scope, "fallback", word());
    let selector = design.add_expr(Expr::new(ExprKind::Signal(selector), word()));
    let index = design.add_expr(Expr::new(ExprKind::Signal(index), word()));
    let zero = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(8).unwrap()),
        false,
        true,
    ));
    let bit_zero = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(1).unwrap()),
        false,
        true,
    ));
    let assign_a = assign_stmt(
        &mut design,
        LValue::ElementSelect {
            value: Box::new(LValue::Signal(a)),
            index,
        },
        bit_zero,
    );
    let assign_b = assign_stmt(&mut design, LValue::Signal(b), zero);
    let condition = design.add_expr(Expr::new(
        ExprKind::ElementSelect {
            value: selector,
            index,
        },
        VirType::Integral {
            width: BitWidth::new(1).unwrap(),
            signed: false,
            four_state: true,
        },
    ));
    let conditional = design.add_statement(Statement::If {
        check: UniquePriorityCheck::Priority,
        condition,
        then_branch: assign_a,
        else_branch: Some(assign_b),
    });
    let assign_c = assign_stmt(&mut design, LValue::Signal(c), zero);
    let assign_d = assign_stmt(&mut design, LValue::Signal(d), zero);
    let inner_case = design.add_statement(Statement::Case {
        condition: CaseCondition::WildcardXOrZ,
        check: UniquePriorityCheck::Unique0,
        subject: selector,
        items: vec![CaseItem {
            matches: vec![InsideItem::Value(zero)],
            body: assign_c,
        }],
        default: Some(assign_d),
    });
    let assign_fallback = assign_stmt(&mut design, LValue::Signal(fallback), zero);
    let body = design.add_statement(Statement::Case {
        condition: CaseCondition::WildcardJustZ,
        check: UniquePriorityCheck::Unique,
        subject: selector,
        items: vec![
            CaseItem {
                matches: vec![InsideItem::Value(zero)],
                body: conditional,
            },
            CaseItem {
                matches: vec![InsideItem::Value(index)],
                body: inner_case,
            },
        ],
        default: Some(assign_fallback),
    });
    let process = Process {
        id: ProcessId(0),
        scope,
        kind: ProcessKind::AlwaysComb,
        body,
        source: None,
    };

    assert_eq!(process.direct_writes(&design), vec![a, b, c, d, fallback]);
}

#[test]
fn immediate_assertion_actions_are_traversed_without_deciding_which_branch_executes() {
    let mut design = Design::new("immediate_actions");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let condition_signal = signal(&mut design, scope, "condition", bit());
    let pass_signal = signal(&mut design, scope, "pass", bit());
    let fail_signal = signal(&mut design, scope, "fail", bit());
    let condition = design.add_expr(Expr::new(ExprKind::Signal(condition_signal), bit()));
    let pass_expr = assign(&mut design, LValue::Signal(pass_signal), condition);
    let fail_expr = assign(&mut design, LValue::Signal(fail_signal), condition);
    let pass = design.add_statement(Statement::Expression(pass_expr));
    let fail = design.add_statement(Statement::Expression(fail_expr));
    let assertion = design.add_statement(Statement::ImmediateAssertion {
        kind: ImmediateAssertionKind::Assert,
        timing: ImmediateAssertionTiming::Simple,
        condition,
        actions: AssertionActionBlock {
            pass: Some(pass),
            fail: Some(fail),
        },
    });
    let guarded = design.add_statement(Statement::If {
        check: UniquePriorityCheck::None,
        condition,
        then_branch: assertion,
        else_branch: None,
    });
    assert_eq!(
        writes(&design, scope, guarded),
        vec![pass_signal, fail_signal]
    );
}

#[test]
fn procedural_assertion_actions_exclude_static_properties_and_declaration_initializers() {
    let mut design = Design::new("procedural_assertions");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let sampled = signal(&mut design, scope, "sampled", bit());
    let pass_signal = signal(&mut design, scope, "pass", bit());
    let fail_signal = signal(&mut design, scope, "fail", bit());
    let static_signal = signal(&mut design, scope, "static_action", bit());
    let init_signal = signal(&mut design, scope, "initializer_effect", bit());
    let zero = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(1).unwrap()),
        false,
        true,
    ));
    let initializer = assign(&mut design, LValue::Signal(init_signal), zero);
    design.set_signal_initializer(sampled, initializer);
    let condition = design.add_expr(Expr::new(ExprKind::Signal(sampled), bit()));
    let sequence = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::Simple {
            expression: condition,
            repetition: None,
        },
        category: TemporalCategory::Sequence,
        source: None,
    });
    let strong = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::StrongWeak {
            strength: Strength::Strong,
            sequence,
        },
        category: TemporalCategory::Property,
        source: None,
    });
    let clock = signal(&mut design, scope, "clock", bit());
    let clock_expr = design.add_expr(Expr::new(ExprKind::Signal(clock), bit()));
    let timing = design.add_timing(TimingControl {
        kind: TimingControlKind::SignalEvent {
            edge: EdgeKind::PosEdge,
            expression: clock_expr,
            iff: None,
        },
        source: None,
    });
    let property = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::Clocking {
            timing,
            expression: strong,
        },
        category: TemporalCategory::Property,
        source: None,
    });
    let pass_expr = assign(&mut design, LValue::Signal(pass_signal), condition);
    let fail_expr = assign(&mut design, LValue::Signal(fail_signal), condition);
    let static_expr = assign(&mut design, LValue::Signal(static_signal), condition);
    let pass = design.add_statement(Statement::Expression(pass_expr));
    let fail = design.add_statement(Statement::Expression(fail_expr));
    let static_action = design.add_statement(Statement::Expression(static_expr));
    design.add_property(Property {
        id: PropertyId(0),
        name: "static_check".into(),
        procedural: false,
        auxiliary: false,
        scope,
        kind: PropertyKind::Assert,
        expression: property,
        actions: AssertionActionBlock {
            pass: Some(static_action),
            fail: None,
        },
        source: None,
    });
    let actions = AssertionActionBlock {
        pass: Some(pass),
        fail: Some(fail),
    };
    let directive = design.add_property(Property {
        id: PropertyId(0),
        scope,
        name: "procedural".into(),
        procedural: true,
        auxiliary: false,
        kind: PropertyKind::Assert,
        source: None,
        expression: property,
        actions,
    });
    for statement in [
        Statement::ConcurrentAssertion(directive),
        Statement::Expect {
            expression: property,
            actions,
        },
    ] {
        let body = design.add_statement(statement);
        assert_eq!(writes(&design, scope, body), vec![pass_signal, fail_signal]);
    }
}

#[test]
fn streaming_writes_include_operand_and_selector_effects_but_exclude_selector_reads() {
    let mut design = Design::new("streaming");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let array = VirType::FixedArray {
        element: Box::new(word()),
        range: IndexRange { left: 0, right: 3 },
    };
    let destination = signal(&mut design, scope, "destination", array.clone());
    let tail = signal(&mut design, scope, "tail", word());
    let operand_effect = signal(&mut design, scope, "operand_effect", word());
    let bound_effect = signal(&mut design, scope, "bound_effect", word());
    let target_effect = signal(&mut design, scope, "target_effect", word());
    let source = signal(&mut design, scope, "source", array.clone());
    let selector = signal(&mut design, scope, "selector", word());
    let source_expr = design.add_expr(Expr::new(ExprKind::Signal(source), array));
    let selector_expr = design.add_expr(Expr::new(ExprKind::Signal(selector), word()));
    let zero = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(8).unwrap()),
        false,
        true,
    ));
    let mut width = BitVector::zero(BitWidth::new(8).unwrap());
    width.value[0] = 1;
    let one = design.add_expr(Expr::constant(width.clone(), false, true));
    width.value[0] = 2;
    let two = design.add_expr(Expr::constant(width, false, true));
    let operand = assign(&mut design, LValue::Signal(operand_effect), zero);
    let bound = assign(&mut design, LValue::Signal(bound_effect), zero);
    let target_index = assign(&mut design, LValue::Signal(target_effect), selector_expr);
    let stream = design.add_expr(Expr::new(
        ExprKind::StreamingConcat(StreamingConcat {
            direction: StreamingDirection::RightToLeft,
            slice_size: 8,
            streams: vec![
                StreamElement {
                    operand,
                    with: None,
                },
                StreamElement {
                    operand: source_expr,
                    with: Some(StreamRange::Range(RangeSelection {
                        kind: RangeSelectionKind::IndexedUp,
                        left: bound,
                        right: one,
                    })),
                },
                StreamElement {
                    operand: source_expr,
                    with: Some(StreamRange::Index(selector_expr)),
                },
            ],
        }),
        VirType::Integral {
            width: BitWidth::new(24).unwrap(),
            signed: false,
            four_state: true,
        },
    ));
    let target = LValue::StreamingConcat(StreamingConcat {
        direction: StreamingDirection::LeftToRight,
        slice_size: 1,
        streams: vec![
            StreamElement {
                operand: LValue::Signal(destination),
                with: Some(StreamRange::Range(RangeSelection {
                    kind: RangeSelectionKind::IndexedUp,
                    left: target_index,
                    right: two,
                })),
            },
            StreamElement {
                operand: LValue::StreamingConcat(StreamingConcat {
                    direction: StreamingDirection::RightToLeft,
                    slice_size: 1,
                    streams: vec![StreamElement {
                        operand: LValue::Signal(tail),
                        with: None,
                    }],
                }),
                with: None,
            },
        ],
    });
    let update = assign(&mut design, target, stream);
    let body = design.add_statement(Statement::Expression(update));
    let process = Process {
        id: ProcessId(0),
        scope,
        kind: ProcessKind::AlwaysComb,
        body,
        source: None,
    };
    assert_eq!(
        process.direct_writes(&design),
        vec![
            destination,
            tail,
            operand_effect,
            bound_effect,
            target_effect
        ]
    );
}
