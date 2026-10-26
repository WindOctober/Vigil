//! Membership registration and instance traversal, not RTL execution.
use vigil::vir::*;

fn bit() -> VirType {
    VirType::Integral {
        width: BitWidth::new(1).unwrap(),
        signed: false,
        four_state: true,
    }
}

fn signal(design: &mut Design, scope: ScopeId, name: &str) -> SignalId {
    design.add_signal(Signal {
        id: SignalId(0),
        name: name.into(),
        scope,
        ty: bit(),
        kind: SignalKind::Wire,
        storage: SignalStorage::Net(NetKind::Wire),
        source: None,
    })
}

fn variable(design: &mut Design, scope: ScopeId, name: &str) -> VariableId {
    design.add_variable(Variable {
        id: VariableId(0),
        name: name.into(),
        scope,
        ty: bit(),
        lifetime: VariableLifetime::Automatic,
        is_const: false,
        initializer: None,
        source: None,
    })
}

#[test]
fn instance_walk_expands_generate_scopes_without_crossing_ownership_boundaries() {
    let mut design = Design::new("members");
    let module = design.add_module("unit");
    let top = design.add_instance(module, ScopeId::ROOT, "top");
    let sibling = design.add_instance(module, ScopeId::ROOT, "sibling");
    let top_scope = design.instance(top).scope;
    let sibling_scope = design.instance(sibling).scope;
    let a = signal(&mut design, top_scope, "a");
    let unrelated = signal(&mut design, sibling_scope, "a");
    let function = design.add_function(top_scope, "f", bit(), VariableLifetime::Automatic);
    let function_scope = design.function(function).scope;
    let local = variable(&mut design, function_scope, "local");
    let block = design.add_scope(top_scope, ScopeKind::Block, "proc_block");
    let block_local = variable(&mut design, block, "local");
    let generate = design.add_scope(top_scope, ScopeKind::Generate, "g");
    let nested = design.add_scope(generate, ScopeKind::Generate, "inner");
    let b = signal(&mut design, nested, "b");
    let generated_child = design.add_instance(module, nested, "generated_child");
    let child_scope = design.instance(generated_child).scope;
    let child_signal = signal(&mut design, child_scope, "child_signal");
    let direct_child = design.add_instance(module, top_scope, "direct_child");
    let empty = design.add_statement(Statement::Empty);
    let process = design.add_process(Process {
        id: ProcessId(0),
        scope: generate,
        kind: ProcessKind::AlwaysComb,
        body: empty,
        source: None,
    });
    let predicate = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(1).unwrap()),
        false,
        true,
    ));
    let temporal = design.add_temporal(TemporalExpr {
        kind: TemporalExprKind::Simple {
            expression: predicate,
            repetition: None,
        },
        category: TemporalCategory::Sequence,
        source: None,
    });
    let property = design.add_property(Property {
        id: PropertyId(0),
        name: "check".into(),
        scope: generate,
        kind: PropertyKind::Assert,
        expression: temporal,
        actions: AssertionActionBlock::default(),
        source: None,
    });
    let assignment = design.add_expr(Expr::new(
        ExprKind::Assignment(AssignmentExpr {
            target: LValue::Signal(a),
            value: predicate,
            kind: AssignmentKind::Blocking,
            op: None,
            timing: None,
        }),
        bit(),
    ));
    let driver = design.add_continuous_assign(ContinuousAssign {
        id: ContinuousAssignId(0),
        scope: generate,
        assignment,
        delay: None,
        strength: None,
        source: None,
    });

    assert_eq!(
        design.scope(ScopeId::ROOT).members(),
        &[
            ScopeMember::Module(module),
            ScopeMember::Instance(top),
            ScopeMember::Instance(sibling),
        ]
    );
    assert_eq!(
        design.top_instances().collect::<Vec<_>>(),
        vec![top, sibling]
    );
    assert_eq!(
        design.scope(top_scope).members(),
        &[
            ScopeMember::Signal(a),
            ScopeMember::Function(function),
            ScopeMember::Scope(block),
            ScopeMember::Scope(generate),
            ScopeMember::Instance(direct_child),
        ]
    );
    assert_eq!(
        design.instance_members(top).collect::<Vec<_>>(),
        vec![
            ScopeMember::Signal(a),
            ScopeMember::Function(function),
            ScopeMember::Scope(block),
            ScopeMember::Scope(generate),
            ScopeMember::Scope(nested),
            ScopeMember::Signal(b),
            ScopeMember::Instance(generated_child),
            ScopeMember::Process(process),
            ScopeMember::Property(property),
            ScopeMember::ContinuousAssign(driver),
            ScopeMember::Instance(direct_child),
        ]
    );
    assert_eq!(
        design.instance_members(sibling).collect::<Vec<_>>(),
        vec![ScopeMember::Signal(unrelated)]
    );
    assert_eq!(
        design.instance_members(generated_child).collect::<Vec<_>>(),
        vec![ScopeMember::Signal(child_signal)]
    );
    assert_eq!(
        design.scope(function_scope).members(),
        &[
            ScopeMember::Variable(design.function(function).return_variable.unwrap()),
            ScopeMember::Variable(local),
        ]
    );
    assert_eq!(
        design.scope(block).members(),
        &[ScopeMember::Variable(block_local)]
    );
}

#[test]
fn rejected_builds_do_not_publish_partial_membership() {
    let mut design = Design::new("rejected");
    let module = design.add_module("unit");
    let instance = design.add_instance(module, ScopeId::ROOT, "top");
    let scope = design.instance(instance).scope;
    let before = design.scope(scope).members().to_vec();
    for kind in [
        ScopeKind::Root,
        ScopeKind::ModuleInstance,
        ScopeKind::Function,
    ] {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            design.add_scope(scope, kind, "orphan");
        }));
        assert!(result.is_err());
        assert_eq!(design.scope(scope).members(), before);
    }
    let non_assignment = design.add_expr(Expr::constant(
        BitVector::zero(BitWidth::new(1).unwrap()),
        false,
        true,
    ));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        design.add_continuous_assign(ContinuousAssign {
            id: ContinuousAssignId(0),
            scope,
            assignment: non_assignment,
            delay: None,
            strength: None,
            source: None,
        });
    }));
    assert!(result.is_err());
    assert!(design.continuous_assignments().is_empty());
    assert_eq!(design.scope(scope).members(), before);
}

#[test]
fn port_and_formal_updates_reject_foreign_owners_without_replacing_existing_data() {
    let mut design = Design::new("bindings");
    let module = design.add_module("unit");
    let first = design.add_instance(module, ScopeId::ROOT, "first");
    let second = design.add_instance(module, ScopeId::ROOT, "second");
    let first_scope = design.instance(first).scope;
    let second_scope = design.instance(second).scope;
    let own = signal(&mut design, first_scope, "input");
    let foreign = signal(&mut design, second_scope, "input");
    let port = ModulePort {
        name: "input".into(),
        direction: PortDirection::Input,
        internal: own,
        connection: None,
        source: None,
    };
    design.set_instance_ports(first, vec![port.clone()]);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        design.set_instance_ports(
            first,
            vec![ModulePort {
                internal: foreign,
                ..port.clone()
            }],
        );
    }));
    assert!(result.is_err());
    assert_eq!(design.instance(first).ports, vec![port]);

    let function =
        design.add_function(first_scope, "f", VirType::Void, VariableLifetime::Automatic);
    let function_scope = design.function(function).scope;
    let own = variable(&mut design, function_scope, "formal");
    let foreign = variable(&mut design, second_scope, "foreign");
    let formal = FormalArgument {
        variable: own,
        direction: ArgumentDirection::Input,
        default: None,
    };
    design.set_function_arguments(function, vec![formal.clone()]);
    for arguments in [
        vec![FormalArgument {
            variable: foreign,
            ..formal.clone()
        }],
        vec![formal.clone(), formal.clone()],
    ] {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            design.set_function_arguments(function, arguments);
        }));
        assert!(result.is_err());
        assert_eq!(design.function(function).arguments, vec![formal.clone()]);
    }
}
