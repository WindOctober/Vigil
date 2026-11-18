//! Package identity, imports, elaboration, and shared storage across native lowering.
use std::path::Path;
use vigil::ffi::{self, CompileRequest};
use vigil::frontend;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
use vigil::vir::*;

fn request(path: &Path) -> CompileRequest {
    CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["top".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        allow_hierarchical_const: false,
    }
}

fn lower(source: &str) -> Result<frontend::LoweredDesign, frontend::FrontendError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("packages.sv");
    std::fs::write(&path, source).unwrap();
    frontend::lower(&request(&path))
}

fn constant(d: &Design, value: &ParameterValue) -> u64 {
    let ParameterValue::Value(id) = value else {
        panic!("value parameter")
    };
    let ExprKind::Constant(v) = &d.expression(*id).kind else {
        panic!("constant")
    };
    v.value[0]
}

#[test]
fn enumerator_references_lower_to_the_original_typed_four_state_value() {
    let loaded = lower(
        r#"
typedef enum bit [2:0] { BASE = 3'd4, NEXT } unit_t;
package codes;
    typedef enum logic signed [3:0] { BASE = -4'sd2, MIXED = 4'b1xz0 } code_t;
endpackage
module top;
    import codes::MIXED;
    unit_t from_unit = NEXT;
    codes::code_t qualified = codes::BASE, imported = MIXED;
endmodule
"#,
    )
    .unwrap();
    let d = &loaded.design;
    for (name, width, signed, four_state, value, x, z) in [
        ("from_unit", 3, false, false, 5, 0, 0),
        ("qualified", 4, true, true, 14, 0, 0),
        ("imported", 4, true, true, 8, 4, 2),
    ] {
        let signal = d.signals().iter().find(|s| s.name == name).unwrap();
        let SignalStorage::Variable {
            initializer: Some(id),
            ..
        } = signal.storage
        else {
            panic!("missing initializer for {name}");
        };
        let expr = d.expression(id);
        assert_eq!(
            expr.ty,
            VirType::Integral {
                width: BitWidth(width),
                signed,
                four_state
            }
        );
        let ExprKind::Constant(bits) = &expr.kind else {
            panic!("enumerator used as a storage reference: {name}");
        };
        assert_eq!(bits.width, BitWidth(width));
        assert_eq!(
            (&bits.value[..], &bits.x_mask[..], &bits.z_mask[..]),
            (&[value][..], &[x][..], &[z][..])
        );
    }
}

#[test]
fn package_imports_reexports_and_shadowing_keep_original_declaration_identity() {
    let loaded = lower(
        r#"
package automatic shared;
    parameter int Width = 4;
    parameter type Word = logic [Width-1:0];
    typedef Word word_t;
    word_t count = 3;
    function word_t next_value(input word_t value = count);
        return value + 1'b1;
    endfunction
endpackage
package exports;
    import shared::count;
    import shared::next_value;
    export shared::*;
endpackage
module reader #(parameter type Word = shared::word_t)(output Word observed);
    import exports::count;
    assign observed = count;
endmodule
import shared::word_t;
module top(input logic clk, input word_t data,
           output word_t left, right, called, defaulted);
    import shared::*;
    localparam int Width = 9;
    logic [Width-1:0] locally_sized;
    reader a(left);
    reader b(right);
    always @(posedge clk) shared::count <= data;
    assign called = next_value(data);
    assign defaulted = exports::next_value();
endmodule
"#,
    )
    .unwrap();
    let d = &loaded.design;
    let package = d.packages().iter().find(|p| p.name == "shared").unwrap();
    assert_eq!(d.scope(package.scope).kind, ScopeKind::Package);
    assert_eq!(package.default_lifetime, VariableLifetime::Automatic);
    assert!(
        d.scope(ScopeId::ROOT)
            .members()
            .contains(&ScopeMember::Package(package.id))
    );
    assert_eq!(
        constant(
            d,
            &package
                .parameters
                .iter()
                .find(|p| p.name == "Width")
                .unwrap()
                .value
        ),
        4
    );
    let alias = &package.type_aliases[0];
    assert_eq!(alias.name, "word_t");
    assert!(matches!(
        alias.ty,
        VirType::PackedArray {
            range: IndexRange { left: 3, right: 0 },
            ..
        }
    ));
    assert!(
        matches!(package.parameters.iter().find(|p| p.name == "Word").unwrap().value, ParameterValue::Type(ref ty) if *ty == alias.ty)
    );
    for instance in d
        .instances()
        .iter()
        .filter(|i| matches!(d.scope(i.scope).name.as_str(), "a" | "b"))
    {
        assert!(
            matches!(&instance.parameters[0].value, ParameterValue::Type(ty) if *ty == alias.ty)
        );
    }
    let globals: Vec<_> = d.signals().iter().filter(|s| s.name == "count").collect();
    assert_eq!(globals.len(), 1, "imports must not copy package storage");
    let shared = globals[0];
    assert_eq!(shared.scope, package.scope);
    assert_eq!(shared.ty, alias.ty);
    assert!(matches!(
        shared.storage,
        SignalStorage::Variable {
            initializer: Some(_),
            ..
        }
    ));
    assert!(d.signals().iter().any(|s| s.name == "locally_sized"
        && matches!(
            s.ty,
            VirType::PackedArray {
                range: IndexRange { left: 8, right: 0 },
                ..
            }
        )));
    let function = d
        .functions()
        .iter()
        .find(|f| f.name == "next_value")
        .unwrap();
    assert_eq!(d.scope(function.scope).parent, Some(package.scope));
    assert_eq!(function.default_lifetime, VariableLifetime::Automatic);
    assert!(function.body.is_some());
    assert!(function.arguments[0].default.is_some());
    let calls: Vec<_> = d
        .expressions
        .iter()
        .filter_map(|e| match &e.kind {
            ExprKind::Call {
                function: id,
                arguments,
            } if *id == function.id => Some(arguments),
            _ => None,
        })
        .collect();
    assert_eq!(calls.len(), 2);
    assert!(
        calls.iter().all(|args| args.len() == 1),
        "Slang binds default actuals"
    );
    assert!(
        d.processes()
            .iter()
            .any(|p| p.direct_writes(d).contains(&shared.id))
    );
    // The IR retains runtime function bodies, but the current executor still
    // refuses unvalidated RTL calls instead of treating them as constants.
    assert!(TransitionSystem::with_expressions(d, &[]).is_err());
}

#[test]
fn package_static_storage_initializes_once_and_is_shared_by_all_readers() {
    let loaded = lower(
        r#"
package automatic shared;
    logic [3:0] count = 3;
    logic [3:0] unknown;
    bit [3:0] two_state;
endpackage
module reader(output logic [3:0] observed);
    import shared::count;
    assign observed = count;
endmodule
module top(input logic clk, input logic [3:0] data,
           output logic [3:0] left, right);
    reader a(left);
    reader b(right);
    initial shared::count = 5;
    always @(posedge clk) shared::count <= data;
endmodule
"#,
    )
    .unwrap();
    let mut d = loaded.design;
    let readers: Vec<_> = d
        .signals()
        .iter()
        .filter(|s| ["left", "right", "observed"].contains(&s.name.as_str()))
        .cloned()
        .collect();
    let observations: Vec<_> = readers
        .into_iter()
        .map(|signal| {
            d.add_expr(Expr {
                kind: ExprKind::Signal(signal.id),
                ty: signal.ty,
                source: signal.source,
            })
        })
        .collect();
    let d = &d;
    let mut s = TransitionSystem::with_expressions(d, &observations).unwrap();
    let count = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "count")
        .unwrap()
        .clone();
    let initial = s
        .initial_state(d, &InitialOptions::default())
        .unwrap()
        .predicate;
    let three = s.formula.logic_known(4, 3, false);
    let declared_three = s.formula.same_value(count.before.clone(), three);
    let wrong_declaration = s.formula.not(declared_three);
    let five = s.formula.logic_known(4, 5, false);
    let starts_five = s.formula.same_value(count.before.clone(), five);
    let mut wrong_start = s.formula.not(starts_five);
    for update in &s.updates {
        let expected = match d.signal(update.signal).name.as_str() {
            "unknown" => s.formula.logic_x(4, false),
            "two_state" => s.formula.logic_known(4, 0, false),
            _ => continue,
        };
        let matches = s.formula.same_value(update.before.clone(), expected);
        let differs = s.formula.not(matches);
        wrong_start = s.formula.or(wrong_start, differs);
    }
    let clk = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "clk")
        .unwrap()
        .clone();
    let data = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "data")
        .unwrap()
        .sampled
        .clone();
    let zero = s.formula.logic_known(1, 0, false);
    let one = s.formula.logic_known(1, 1, false);
    let before = s.formula.same_value(clk.before, zero);
    let after = s.formula.same_value(clk.sampled, one);
    let updated = s.formula.same_value(count.after.clone(), data);
    let mut wrong = s.formula.not(updated);
    for expr in observations {
        let agrees = s
            .formula
            .same_value(s.post_expressions[&expr].clone(), count.after.clone());
        let differs = s.formula.not(agrees);
        wrong = s.formula.or(wrong, differs);
    }
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (assertions, expected) in [
            (vec![s.declaration_initial.clone()], Status::Sat),
            (
                vec![s.declaration_initial.clone(), wrong_declaration.clone()],
                Status::Unsat,
            ),
            (vec![initial.clone()], Status::Sat),
            (vec![initial.clone(), wrong_start.clone()], Status::Unsat),
            (
                vec![s.relation.clone(), before.clone(), after.clone()],
                Status::Sat,
            ),
            (
                vec![
                    s.relation.clone(),
                    before.clone(),
                    after.clone(),
                    wrong.clone(),
                ],
                Status::Unsat,
            ),
        ] {
            assert_eq!(
                solver
                    .check(&Query::new(&assertions, &[]).unwrap())
                    .unwrap()
                    .status,
                expected,
                "{backend:?}"
            );
        }
    }
}

#[test]
fn original_br_math_elaboration_constants_and_functions_are_retained() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("top.sv");
    std::fs::write(
        &path,
        r#"
module top;
    localparam int A = br_math::align_up(5, 4);
    localparam int B = br_math::ceil_div(7, 3);
    localparam int C = br_math::clamped_clog2(1);
    localparam int D = br_math::clamped_clog2(9);
    logic [A-1:0] data;
endmodule
"#,
    )
    .unwrap();
    let mut req = request(&path);
    req.source_files.insert(
        0,
        format!(
            "{}/benchmark/Liveness/bedrock-rtl/upstream/pkg/br_math_pkg.sv",
            env!("CARGO_MANIFEST_DIR")
        ),
    );
    let loaded = frontend::lower(&req).unwrap();
    let d = &loaded.design;
    let package = d.packages().iter().find(|p| p.name == "br_math").unwrap();
    assert_eq!(package.default_lifetime, VariableLifetime::Static);
    assert!(d.functions().iter().any(|f| f.name == "align_up"
        && d.scope(f.scope).parent == Some(package.scope)
        && f.body.is_some()));
    let top = d.instance(d.top_instances().next().unwrap());
    for (name, expected) in [("A", 8), ("B", 3), ("C", 1), ("D", 4)] {
        assert_eq!(
            constant(
                d,
                &top.parameters
                    .iter()
                    .find(|p| p.name == name)
                    .unwrap()
                    .value
            ),
            expected
        );
    }
    assert!(d.signals().iter().any(|s| s.name == "data"
        && matches!(
            s.ty,
            VirType::PackedArray {
                range: IndexRange { left: 7, right: 0 },
                ..
            }
        )));
}

#[test]
fn illegal_package_lookup_and_unsupported_members_fail_closed() {
    for source in [
        "package a; int x; endpackage package b; int x; endpackage module top; import a::*; import b::*; initial x = 1; endmodule",
        "package p; int x = top.x; endpackage module top; int x; endmodule",
        "int outer; package p; int x = outer; endpackage module top; endmodule",
        "package p; int x; endpackage module top; import p::x; int x; endmodule",
        "package p; wire x = 1'b1; endpackage module top; endmodule",
        "package p; typedef enum bit { A, B } t; endpackage module top; p::t invalid = 1'b1; endmodule",
        "package p; int x; endpackage package q; import p::*; export p::*; endpackage module top; initial q::x = 1; endmodule",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("illegal.sv");
        std::fs::write(&path, source).unwrap();
        assert!(!ffi::compile(&request(&path)).unwrap().ok);
        assert!(frontend::lower(&request(&path)).is_err());
    }
    for source in [
        "package p; class C; int x; endclass endpackage module top; endmodule",
        "package p; task t; endtask endpackage module top; endmodule",
        "package p; typedef struct { int x; } S; endpackage module top; endmodule",
    ] {
        assert!(
            lower(source).is_err(),
            "unsupported package member must not disappear"
        );
    }
}
