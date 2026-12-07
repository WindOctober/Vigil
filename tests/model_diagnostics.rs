use vigil::ffi::{self, CompileRequest};
use vigil::frontend::{Lowering, lower_with_model};

fn design() -> (tempfile::TempDir, CompileRequest) {
    let dir = tempfile::tempdir().unwrap();
    let rtl = dir.path().join("dut.sv");
    std::fs::write(
        &rtl,
        "module child(input logic rtl_warning_port); endmodule
         module dut(input logic clk, valid);
             child unconnected();
         endmodule",
    )
    .unwrap();
    let request = CompileRequest {
        source_files: vec![rtl.to_str().unwrap().into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec!["dut".into()],
        parameters: vec![],
    };
    (dir, request)
}

fn model_error(request: &CompileRequest, members: &str) -> String {
    lower_with_model(
        request,
        &format!(
            "module Model;
             (* vig_node, vig_initial *) property Any; 1'b1; endproperty
             (* vig_edge, vig_from=\"Any\", vig_to=\"Any\" *) property Step; 1'b1; endproperty
             {members}
             endmodule"
        ),
        "candidate.sva",
    )
    .unwrap_err()
    .to_string()
}

fn assert_slang_error(error: &str, file: &str, message: &str) {
    let location = error
        .lines()
        .find_map(|line| line.split_once(&format!("{file}:")))
        .unwrap_or_else(|| panic!("missing diagnostic location: {error}"))
        .1;
    let mut fields = location.splitn(3, ':');
    assert!(fields.next().unwrap().parse::<usize>().unwrap() > 0);
    assert!(fields.next().unwrap().parse::<usize>().unwrap() > 0);
    assert!(
        fields.next().unwrap().starts_with(" error:") && error.contains(message),
        "{error}"
    );
    assert!(
        !error.contains("must have a one-bit integral result"),
        "{error}"
    );
    assert!(
        !error.contains("must be a current-state expression"),
        "{error}"
    );
}

#[test]
fn nested_unresolved_paths_report_the_original_slang_error_without_rtl_warnings() {
    let (_dir, request) = design();
    let rtl = ffi::compile(&request).unwrap();
    assert!(rtl.ok, "{:?}", rtl.diagnostics);
    assert!(
        rtl.diagnostics
            .iter()
            .any(|d| d.contains("warning:") && d.contains("rtl_warning_port")),
        "{:?}",
        rtl.diagnostics
    );
    for role in ["vig_node", "vig_lemma"] {
        for expression in [
            "dut.nonexistent.state_q != 3'd7",
            "(dut.nonexistent.state_q != 3'd7) || valid",
            "!$isunknown(dut.nonexistent.state_q)",
        ] {
            let error = model_error(
                &request,
                &format!("(* {role} *) property Broken; {expression}; endproperty"),
            );
            assert!(
                error.contains("model property Broken failed to bind"),
                "{error}"
            );
            assert_slang_error(
                &error,
                "candidate.sva",
                "could not resolve hierarchical path name 'nonexistent'",
            );
            assert!(
                !error.contains("warning:") && !error.contains("dut.sv:"),
                "{error}"
            );
        }
    }
}

#[test]
fn syntax_and_undeclared_names_report_slang_errors_at_the_candidate_location() {
    let (_dir, request) = design();
    for (members, message) in [
        (
            "(* vig_node *) property Broken; valid || ; endproperty",
            "expected expression",
        ),
        (
            "(* vig_node *) property Broken; missing_signal; endproperty",
            "undeclared identifier 'missing_signal'",
        ),
        (
            "function automatic bit broken(input bit x); if (x) return missing_in_helper; return x; endfunction",
            "undeclared identifier 'missing_in_helper'",
        ),
        (
            r#"(* vig_observe="schedule_before", vig_of="a:b" *) missing_alias_type observed;"#,
            "undeclared identifier 'missing_alias_type'",
        ),
    ] {
        assert_slang_error(&model_error(&request, members), "candidate.sva", message);
    }

    let error = Lowering::for_targets(&[])
        .with_lemmas(
            "module Lemmas;
             (* vig_temporal_lemma *) property Broken;
               @(posedge clk) s_eventually missing_in_lemma;
             endproperty endmodule",
            "lemmas.sva",
        )
        .design(&request)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("temporal lemma Broken failed to bind"),
        "{error}"
    );
    assert_slang_error(
        &error,
        "lemmas.sva",
        "undeclared identifier 'missing_in_lemma'",
    );
}

#[test]
fn valid_but_incompatible_types_report_resolved_width_and_signedness() {
    let (_dir, request) = design();
    for (expression, details) in [
        ("valid ? 1 : 0", "32-bit signed type 'logic signed[31:0]'"),
        ("2'b01", "2-bit unsigned type"),
    ] {
        let error = model_error(
            &request,
            &format!("(* vig_node *) property Wide; {expression}; endproperty"),
        );
        assert!(
            error.contains("model property Wide must have a one-bit integral result"),
            "{error}"
        );
        assert!(error.contains(details), "{error}");
        assert!(
            error.contains("use 1'b0/1'b1, != 0, or logical &&/||"),
            "{error}"
        );
    }
    for (members, details) in [
        (
            r#"(* vig_rank, vig_region="Any" *) property Signed; 3'sd1; endproperty"#,
            "rank properties require an unsigned integral expression (got 3-bit signed type",
        ),
        (
            r#"(* vig_precheck_support, vig_on="Any" *) property Support; 0.5; endproperty"#,
            "precheck support requires an integral expression (got non-integral type 'real')",
        ),
        (
            "(* vig_node *) property Real; 0.5; endproperty",
            "must have a one-bit integral result (got non-integral type 'real')",
        ),
        (
            r#"(* vig_observe="schedule_before", vig_of="a:b" *) real observed;"#,
            "observation aliases require integral types (got 'real')",
        ),
    ] {
        let error = model_error(&request, members);
        assert!(error.contains(details), "{error}");
    }
}
