//! Structural branch traversal, not wildcard matching or qualifier evaluation.
use vigil::vir::*;

fn word() -> VirType {
    VirType::Integral {
        width: BitWidth::new(8).unwrap(),
        signed: false,
        four_state: true,
    }
}

fn signal(design: &mut Design, scope: ScopeId, name: &str) -> SignalId {
    design.add_signal(Signal {
        id: SignalId(0),
        name: name.into(),
        scope,
        ty: word(),
        kind: SignalKind::Auxiliary,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    })
}

fn assign(design: &mut Design, target: LValue, value: ExprId) -> StatementId {
    let expression = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target,
            value,
            kind: AssignmentKind::Blocking,
            op: None,
            timing: None,
        }),
        design.expression(value).ty.clone(),
    ));
    design.add_statement(Statement::Expression(expression))
}

#[test]
fn qualified_wildcard_cases_visit_every_branch_without_writing_read_selectors() {
    let mut design = Design::new("qualified_cases");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let selector = signal(&mut design, scope, "selector");
    let index = signal(&mut design, scope, "index");
    let a = signal(&mut design, scope, "a");
    let b = signal(&mut design, scope, "b");
    let c = signal(&mut design, scope, "c");
    let d = signal(&mut design, scope, "d");
    let fallback = signal(&mut design, scope, "fallback");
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
    let assign_a = assign(
        &mut design,
        LValue::ElementSelect {
            value: Box::new(LValue::Signal(a)),
            index,
        },
        bit_zero,
    );
    let assign_b = assign(&mut design, LValue::Signal(b), zero);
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
    let assign_c = assign(&mut design, LValue::Signal(c), zero);
    let assign_d = assign(&mut design, LValue::Signal(d), zero);
    let inner_case = design.add_statement(Statement::Case {
        condition: CaseCondition::WildcardXOrZ,
        check: UniquePriorityCheck::Unique0,
        subject: selector,
        items: vec![CaseItem {
            matches: vec![zero],
            body: assign_c,
        }],
        default: Some(assign_d),
    });
    let assign_fallback = assign(&mut design, LValue::Signal(fallback), zero);
    let body = design.add_statement(Statement::Case {
        condition: CaseCondition::WildcardJustZ,
        check: UniquePriorityCheck::Unique,
        subject: selector,
        items: vec![
            CaseItem {
                matches: vec![zero],
                body: conditional,
            },
            CaseItem {
                matches: vec![index],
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
