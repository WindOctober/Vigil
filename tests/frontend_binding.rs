//! Semantic boundaries for proof-name binding and degenerate SVA predicates.
use vigil::ffi::CompileRequest;
use vigil::frontend::{FrontendError, LoweredModel, lower_with_model};
use vigil::vir::*;

fn load(rtl: &str, members: &str, target: &str) -> Result<LoweredModel, FrontendError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, rtl).unwrap();
    lower_with_model(
        &CompileRequest {
            source_files: vec![path.to_string_lossy().into_owned()],
            allow_hierarchical_const: false,
            include_dirs: vec![],
            defines: vec![],
            top_modules: vec!["dut".into()],
            parameters: vec![],
        },
        &format!(
            r#"(* vig_scope="dut" {target} *) module Proof;
            {members}
            (* vig_edge, vig_from="Region", vig_to="Region" *)
            property Step; 1'b1; endproperty
            endmodule"#
        ),
        "proof.sva",
    )
}

const REGION: &str = "(* vig_node, vig_initial *) property Region; 1'b1; endproperty";

#[test]
fn hierarchical_predicates_bind_existing_storage_without_relaxing_helper_purity() {
    let rtl = r#"
        module child(input logic clk);
            logic [7:0] q;
            always_ff @(posedge clk) q <= q + 1'b1;
        endmodule
        module dut(input logic clk);
            child u(clk);
        endmodule"#;
    let loaded = load(rtl, &REGION.replace("1'b1", "dut.u.q === 8'h3c"), "").unwrap();
    let d = &loaded.design.design;
    let ExprKind::Binary { left, .. } = d.expression(loaded.graph.nodes()[0].predicate).kind else {
        panic!("missing hierarchical predicate");
    };
    let ExprKind::Signal(signal) = d.expression(left).kind else {
        panic!("hierarchical reference did not resolve to RTL storage");
    };
    assert_eq!(
        vigil::symbolic::State::arbitrary(d)
            .unwrap()
            .resolve_signal("dut.u.q")
            .unwrap(),
        signal
    );

    let helper =
        "function automatic logic same(input logic [7:0] a); return a === 8'h3c; endfunction";
    load(
        rtl,
        &format!("{helper} {}", REGION.replace("1'b1", "same(dut.u.q)")),
        "",
    )
    .unwrap();
    let hidden = helper.replace("a === 8'h3c", "dut.u.q === 8'h3c");
    let error = load(
        rtl,
        &format!("{hidden} {}", REGION.replace("1'b1", "same(8'h00)")),
        "",
    )
    .unwrap_err()
    .to_string();
    assert!(
        error.contains("dependencies must be passed as arguments"),
        "{error}"
    );
    assert!(load(rtl, &REGION.replace("1'b1", "dut.u.q++ == 8'h3c"), "").is_err());
}

#[test]
fn generated_targets_are_instance_local_and_ambiguous_names_are_rejected() {
    let rtl = r#"
        module child(input logic clk, p);
            Target: assert property (@(posedge clk) p);
        endmodule
        module dut(input logic clk, p);
            child u(clk, p);
            if (1) begin : outer_block
                if (1) begin : inner_block
                    Target: assert property (@(posedge clk) p);
                end
            end
        endmodule"#;
    let selected = ", vig_target=\"Target\"";
    let loaded = load(rtl, REGION, selected).unwrap();
    let d = &loaded.design.design;
    let target = d.property(loaded.graph.contract().target.unwrap());
    assert_eq!(d.scope(target.scope).kind, ScopeKind::Generate);
    assert_eq!(d.instance_scope(target.scope), Some(loaded.graph.scope()));
    // The child assertion remains distinct, rather than becoming a second target.
    assert!(
        d.properties()
            .iter()
            .any(|p| p.name == "Target" && d.instance_scope(p.scope) != Some(loaded.graph.scope()))
    );
    let ambiguous = rtl.replace(
        "child u(clk, p);",
        "child u(clk, p); Target: assert property (@(posedge clk) p);",
    );
    assert!(
        load(&ambiguous, REGION, selected)
            .unwrap_err()
            .to_string()
            .contains("exactly one RTL assertion")
    );
    let child_only = rtl.replace(
        "Target: assert property (@(posedge clk) p);\n                end",
        "Other: assert property (@(posedge clk) p);\n                end",
    );
    assert!(
        load(&child_only, REGION, selected)
            .unwrap_err()
            .to_string()
            .contains("exactly one RTL assertion")
    );
}

#[test]
fn false_and_unknown_assertion_predicates_remain_values_not_empty_sequences() {
    for (literal, payload, x, z) in [("0", 0, 0, 0), ("x", 0, 1, 0), ("z", 0, 0, 1)] {
        let rtl = format!(
            "module dut(input logic clk); Target: assert property (@(posedge clk) s_eventually 1'b{literal}); endmodule"
        );
        let loaded = load(&rtl, REGION, ", vig_target=\"Target\"").unwrap();
        let d = &loaded.design.design;
        let target = d.property(loaded.graph.contract().target.unwrap());
        let TemporalExprKind::Clocking { expression, .. } = d.temporal(target.expression).kind
        else {
            panic!()
        };
        let TemporalExprKind::Unary {
            op: UnaryTemporalOp::SEventually,
            operand,
            ..
        } = d.temporal(expression).kind
        else {
            panic!()
        };
        let TemporalExprKind::Simple {
            expression,
            repetition: None,
        } = d.temporal(operand).kind
        else {
            panic!()
        };
        let ExprKind::Constant(value) = &d.expression(expression).kind else {
            panic!()
        };
        assert_eq!(value.width.get(), 1);
        assert_eq!(value.value, [payload]);
        assert_eq!(value.x_mask, [x]);
        assert_eq!(value.z_mask, [z]);
    }
    let loaded = load("module dut(input logic clk); Target: assert property (@(posedge clk) not (1'b0[*2])); endmodule", REGION, ", vig_target=\"Target\"").unwrap();
    let d = &loaded.design.design;
    assert!(d.temporals.iter().any(|t| match &t.kind {
        TemporalExprKind::Simple {
            expression,
            repetition: Some(repetition),
        } if repetition.range == CycleRange::new(2, Some(2)).unwrap() => {
            matches!(&d.expression(*expression).kind, ExprKind::Constant(value)
                    if value.value == [0] && value.x_mask == [0] && value.z_mask == [0])
        }
        _ => false,
    }));
}
