//! Regression tests for nested assignment traversal, not assignment evaluation.
use vigil::vir::*;

fn word() -> VirType {
    VirType::Integral {
        width: BitWidth::new(8).unwrap(),
        signed: false,
        four_state: true,
    }
}

fn assign(design: &mut Design, target: LValue, value: ExprId) -> ExprId {
    design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target,
            value,
            kind: AssignmentKind::Blocking,
            op: None,
            timing: None,
        }),
        word(),
    ))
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
