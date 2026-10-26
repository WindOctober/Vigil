//! Nested lvalue write-target traversal; no expression evaluation.
use vigil::vir::*;

fn integral(width: u32, signed: bool, four_state: bool) -> VirType {
    VirType::Integral {
        width: BitWidth::new(width).unwrap(),
        signed,
        four_state,
    }
}

fn constant(design: &mut Design, value: u64, width: u32) -> ExprId {
    let mut bits = BitVector::zero(BitWidth::new(width).unwrap());
    bits.value[0] = value;
    design.add_expr(Expr::constant(bits, false, false))
}

fn signal(design: &mut Design, name: &str, ty: VirType) -> (SignalId, ExprId) {
    let id = design.add_signal(Signal {
        id: SignalId(0),
        scope: vigil::vir::ScopeId::ROOT,
        name: name.into(),
        ty: ty.clone(),
        kind: SignalKind::State,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    });
    (id, design.add_expr(Expr::new(ExprKind::Signal(id), ty)))
}

#[test]
fn nested_selected_and_concatenated_lvalues_collect_storage_not_indices() {
    let mut design = Design::new("writes");
    let (mem, _) = signal(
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
    let (out, _) = signal(&mut design, "out", integral(4, false, true));
    let (_, address) = signal(&mut design, "address", integral(8, false, false));
    let (_, base) = signal(&mut design, "base", integral(32, true, false));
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
            op: None,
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
