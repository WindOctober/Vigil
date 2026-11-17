use std::path::PathBuf;

use vigil::ffi::CompileRequest;
use vigil::frontend::lower;
use vigil::symbolic::{DeclarationInitialization, Initializer, State, StorageId, Value, ValueKind};
use vigil::vir::*;

fn integral(width: u32, four_state: bool) -> VirType {
    VirType::Integral {
        width: BitWidth::new(width).unwrap(),
        signed: false,
        four_state,
    }
}

fn signal(design: &mut Design, scope: ScopeId, name: &str, ty: VirType) -> SignalId {
    design.add_signal(Signal {
        id: SignalId(0),
        name: name.into(),
        scope,
        ty,
        kind: SignalKind::Auxiliary,
        storage: SignalStorage::Variable {
            initializer: None,
            is_const: false,
        },
        source: None,
    })
}

fn bits(value: &Value) -> &BitVector {
    match value.kind() {
        ValueKind::Bits(bits) => bits,
        other => panic!("expected a concrete four-state value, got {other:?}"),
    }
}

#[test]
fn variable_defaults_preserve_unknowns_padding_and_array_bounds() {
    let logic = Value::default_variable(&integral(70, true)).unwrap();
    assert_eq!(bits(&logic).value, [0, 0]);
    assert_eq!(bits(&logic).x_mask, [u64::MAX, 0x3f]);
    assert_eq!(bits(&logic).z_mask, [0, 0]);
    let bit = Value::default_variable(&integral(70, false)).unwrap();
    assert_eq!(bits(&bit).value, [0, 0]);
    assert_eq!(bits(&bit).x_mask, [0, 0]);

    let packed = VirType::PackedArray {
        element: Box::new(integral(3, true)),
        range: IndexRange {
            left: -1,
            right: -4,
        },
        signed: true,
    };
    let array = VirType::FixedArray {
        element: Box::new(packed.clone()),
        range: IndexRange { left: -2, right: 1 },
    };
    let value = Value::default_variable(&array).unwrap();
    for index in -2..=1 {
        assert_eq!(value.element(index).unwrap().ty(), &packed);
        assert_eq!(bits(value.element(index).unwrap()).width.get(), 12);
        assert_eq!(bits(value.element(index).unwrap()).x_mask, [0xfff]);
    }
    assert!(value.element(-3).is_err());
    assert!(value.element(2).is_err());
    assert!(
        matches!(Value::default_variable(&VirType::String).unwrap().kind(), ValueKind::String(bytes) if bytes.is_empty())
    );
    assert!(Value::default_variable(&VirType::Void).is_err());
}

#[test]
fn arbitrary_states_preserve_aliases_without_aliasing_instances_or_snapshots() {
    let mut design = Design::new("top");
    let module = design.add_module("cell");
    let a = design.add_instance(module, ScopeId::ROOT, "a");
    let b = design.add_instance(module, ScopeId::ROOT, "b");
    let a_scope = design.instance(a).scope;
    let b_scope = design.instance(b).scope;
    let aq = signal(&mut design, a_scope, "q", integral(8, true));
    let bq = signal(&mut design, b_scope, "q", integral(8, true));
    let function = design.add_function(
        a_scope,
        "step",
        integral(8, true),
        VariableLifetime::Automatic,
    );
    let local = design.function(function).return_variable.unwrap();
    let first = State::arbitrary(&design).unwrap();
    let fork = first.clone();
    let next = State::arbitrary(&design).unwrap();
    assert_eq!(first.resolve_signal("a.q").unwrap(), aq);
    assert_eq!(first.resolve_signal("b.q").unwrap(), bq);
    assert!(first.resolve_signal("q").is_err());
    assert!(first.get(StorageId::Variable(local)).is_err());
    assert_eq!(
        first.get(StorageId::Signal(aq)).unwrap(),
        fork.get(StorageId::Signal(aq)).unwrap()
    );
    assert_ne!(
        first.get(StorageId::Signal(aq)).unwrap(),
        first.get(StorageId::Signal(bq)).unwrap()
    );
    assert_ne!(
        first.get(StorageId::Signal(aq)).unwrap(),
        next.get(StorageId::Signal(aq)).unwrap()
    );
    assert!(matches!(
        first.get(StorageId::Signal(aq)).unwrap().kind(),
        ValueKind::Symbol(_)
    ));
}

#[test]
fn declaration_initializers_preserve_x_z_and_defer_runtime_evaluation() {
    let mut design = Design::new("init");
    let module = design.add_module("init");
    let instance = design.add_instance(module, ScopeId::ROOT, "init");
    let scope = design.instance(instance).scope;
    let q = signal(&mut design, scope, "q", integral(4, true));
    let r = signal(&mut design, scope, "r", integral(4, true));
    let init = design.add_expr(Expr::constant(
        BitVector {
            width: BitWidth(4),
            value: vec![0b1001],
            x_mask: vec![0b0100],
            z_mask: vec![0b0010],
        },
        false,
        true,
    ));
    design.set_signal_initializer(q, init);
    let runtime = design.add_expr(Expr::new(ExprKind::Signal(q), integral(4, true)));
    design.set_signal_initializer(r, runtime);
    let initial = DeclarationInitialization::from_design(&design).unwrap();
    let q_init = initial
        .variables()
        .iter()
        .find(|v| v.target == StorageId::Signal(q))
        .unwrap();
    assert_eq!(bits(&q_init.default).x_mask, [0xf]);
    let q_value = bits(q_init.constant_value().unwrap());
    assert_eq!(q_value.value, [0b1001]);
    assert_eq!(q_value.x_mask, [0b0100]);
    assert_eq!(q_value.z_mask, [0b0010]);
    let r_init = initial
        .variables()
        .iter()
        .find(|v| v.target == StorageId::Signal(r))
        .unwrap();
    assert_eq!(r_init.initializer, Some(Initializer::Expression(runtime)));
    assert!(r_init.constant_value().is_err());
}

#[test]
fn array_initializers_follow_declaration_order_and_static_locals_have_storage() {
    let mut design = Design::new("arrays");
    let module = design.add_module("arrays");
    let instance = design.add_instance(module, ScopeId::ROOT, "arrays");
    let scope = design.instance(instance).scope;
    let ty = VirType::FixedArray {
        element: Box::new(integral(8, false)),
        range: IndexRange { left: 1, right: -1 },
    };
    let id = signal(&mut design, scope, "table", ty.clone());
    let elements = [11, 22, 33].map(|value| {
        design.add_expr(Expr::constant(
            BitVector {
                width: BitWidth(8),
                value: vec![value],
                x_mask: vec![0],
                z_mask: vec![0],
            },
            false,
            false,
        ))
    });
    let initializer = design.add_expr(Expr::new(ExprKind::ArrayConstant(elements.to_vec()), ty));
    design.set_signal_initializer(id, initializer);
    let local = design.add_variable(Variable {
        id: VariableId(0),
        name: "saved".into(),
        scope,
        ty: integral(8, false),
        lifetime: VariableLifetime::Static,
        is_const: false,
        initializer: None,
        source: None,
    });
    let plan = DeclarationInitialization::from_design(&design).unwrap();
    let array = plan
        .variables()
        .iter()
        .find(|v| v.target == StorageId::Signal(id))
        .unwrap()
        .constant_value()
        .unwrap();
    assert_eq!(bits(array.element(1).unwrap()).value, [11]);
    assert_eq!(bits(array.element(0).unwrap()).value, [22]);
    assert_eq!(bits(array.element(-1).unwrap()).value, [33]);
    let saved = plan
        .variables()
        .iter()
        .find(|v| v.target == StorageId::Variable(local))
        .unwrap();
    assert_eq!(bits(saved.constant_value().unwrap()).value, [0]);
    assert!(matches!(
        State::arbitrary(&design)
            .unwrap()
            .get(StorageId::Variable(local))
            .unwrap()
            .kind(),
        ValueKind::Symbol(_)
    ));
}

#[test]
fn real_lfsr_storage_is_symbolic_for_induction_and_uninitialized_before_reset() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for width in [8, 32] {
        let lowered = lower(&CompileRequest {
            source_files: vec![
                root.join("benchmark/Liveness/opentitan-fpv/local/prim_lfsr.sv")
                    .display()
                    .to_string(),
            ],
            allow_hierarchical_const: false,
            include_dirs: vec![
                root.join("benchmark/Liveness/opentitan-fpv/upstream/hw/ip/prim/rtl")
                    .display()
                    .to_string(),
            ],
            defines: vec!["FORMAL_LFSR_RETURN".into()],
            top_modules: vec!["prim_lfsr".into()],
            parameters: vec![format!("LfsrDw={width}")],
        })
        .unwrap();
        let state = State::arbitrary(&lowered.design).unwrap();
        let q = state.resolve_signal("prim_lfsr.lfsr_q").unwrap();
        let clk = state.resolve_signal("prim_lfsr.clk_i").unwrap();
        assert!(matches!(
            state.get(StorageId::Signal(q)).unwrap().kind(),
            ValueKind::Symbol(_)
        ));
        assert!(matches!(
            state.get(StorageId::Signal(clk)).unwrap().kind(),
            ValueKind::Symbol(_)
        ));
        let plan = DeclarationInitialization::from_design(&lowered.design).unwrap();
        let initial = plan
            .variables()
            .iter()
            .find(|v| v.target == StorageId::Signal(q))
            .unwrap();
        assert!(initial.initializer.is_none());
        let value = bits(initial.constant_value().unwrap());
        assert_eq!(value.width.get(), width);
        assert_eq!(value.value, [0]);
        assert_eq!(value.x_mask, [(1u64 << width) - 1]);
        assert!(
            !plan
                .variables()
                .iter()
                .any(|v| v.target == StorageId::Signal(clk))
        );
        for variable in lowered.design.variables() {
            if variable.lifetime == VariableLifetime::Automatic {
                assert!(state.get(StorageId::Variable(variable.id)).is_err());
                assert!(
                    !plan
                        .variables()
                        .iter()
                        .any(|v| v.target == StorageId::Variable(variable.id))
                );
            }
        }
    }
}
