//! Scope and function declaration allocation, not function execution.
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
