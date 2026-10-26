//! Tests for scope allocation and direct write traversal, not function execution.
use vigil::vir::*;

fn word(width: u32) -> VirType {
    VirType::Integral {
        width: BitWidth::new(width).unwrap(),
        signed: false,
        four_state: true,
    }
}

#[test]
fn instance_specializations_allocate_independent_function_scopes_and_results() {
    let mut design = Design::new("hierarchy");
    let module = design.add_module("prim_lfsr");
    let first = design.add_instance(module, ScopeId::ROOT, "lfsr8");
    let parent = design.instance(first).scope;
    let second = design.add_instance(module, parent, "lfsr16");
    let second_scope = design.instance(second).scope;
    assert_eq!(design.scope(second_scope).parent, Some(parent));

    let mut result_ids = Vec::new();
    for (scope, width) in [(parent, 8), (second_scope, 16)] {
        let id = design.add_function(
            scope,
            "compute_next_state",
            word(width),
            VariableLifetime::Automatic,
        );
        let function = design.function(id);
        let result = function.return_variable.expect("non-void function result");
        assert_eq!(design.scope(function.scope).parent, Some(scope));
        assert_eq!(design.variable(result).scope, function.scope);
        assert_eq!(design.variable(result).ty, word(width));
        assert_eq!(
            design.variable(result).lifetime,
            VariableLifetime::Automatic
        );
        result_ids.push(result);
    }
    // Generated declaration identities must not alias across specializations.
    assert_ne!(result_ids[0], result_ids[1]);
    let variables_before = design.variables.len();
    let void = design.add_function(parent, "notify", VirType::Void, VariableLifetime::Static);
    assert!(design.function(void).return_variable.is_none());
    assert_eq!(design.variables.len(), variables_before);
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
        ty: word(8),
        kind: SignalKind::State,
        source: None,
    });
    let function = design.add_function(scope, "step", word(8), VariableLifetime::Automatic);
    let function_scope = design.function(function).scope;
    let next = design.add_variable(Variable {
        id: VariableId(0),
        name: "next".into(),
        scope: function_scope,
        ty: word(8),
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
    let update_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Variable(next),
            value,
            kind: AssignmentKind::Blocking,
            op: Some(CompoundAssignmentOp::BitXor),
            timing: None,
        }),
        design.expression(value).ty.clone(),
    ));
    let update = design.add_statement(Statement::Expression(update_expr));
    let returned = design.add_expr(Expr::new(ExprKind::Variable(next), word(8)));
    let return_stmt = design.add_statement(Statement::Return(Some(returned)));
    let decl = design.add_statement(Statement::VariableDecl(next));
    let body = design.add_statement(Statement::Block {
        kind: StatementBlockKind::Sequential,
        scope: Some(function_scope),
        statements: vec![decl, update, return_stmt],
    });
    design.functions[function.0 as usize].body = Some(body);
    let call = design.add_expr(Expr::new(
        ExprKind::Call {
            function,
            arguments: Vec::new(),
        },
        word(8),
    ));
    let direct_expr = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(q),
            value: call,
            kind: AssignmentKind::Blocking,
            op: Some(CompoundAssignmentOp::BitXor),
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
            op: None,
        }),
        design.expression(value).ty.clone(),
    ));
    let hidden = design.add_statement(Statement::Expression(hidden_expr));
    let body = design.add_statement(Statement::Block {
        kind: StatementBlockKind::Sequential,
        scope: Some(function_scope),
        statements: vec![decl, update, hidden, return_stmt],
    });
    design.functions[function.0 as usize].body = Some(body);
    let call_stmt = design.add_statement(Statement::Expression(call));
    let process = Process {
        body: call_stmt,
        ..process
    };
    assert!(process.direct_writes(&design).is_empty());
}
