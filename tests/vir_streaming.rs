//! Streaming operand and selector traversal, not packing or unpacking evaluation.
use vigil::vir::*;

fn byte() -> VirType {
    VirType::Integral {
        width: BitWidth::new(8).unwrap(),
        signed: false,
        four_state: true,
    }
}

fn signal(design: &mut Design, scope: ScopeId, name: &str, ty: VirType) -> SignalId {
    design.add_signal(Signal {
        id: SignalId(0),
        scope,
        name: name.into(),
        ty,
        kind: SignalKind::State,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    })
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
        design.expression(value).ty.clone(),
    ))
}

#[test]
fn streaming_writes_include_operand_and_selector_effects_but_exclude_selector_reads() {
    let mut design = Design::new("streaming");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let array = VirType::FixedArray {
        element: Box::new(byte()),
        range: IndexRange { left: 0, right: 3 },
    };
    let destination = signal(&mut design, scope, "destination", array.clone());
    let tail = signal(&mut design, scope, "tail", byte());
    let operand_effect = signal(&mut design, scope, "operand_effect", byte());
    let bound_effect = signal(&mut design, scope, "bound_effect", byte());
    let target_effect = signal(&mut design, scope, "target_effect", byte());
    let source = signal(&mut design, scope, "source", array.clone());
    let selector = signal(&mut design, scope, "selector", byte());
    let source_expr = design.add_expr(Expr::new(ExprKind::Signal(source), array));
    let selector_expr = design.add_expr(Expr::new(ExprKind::Signal(selector), byte()));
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
