use serde_json::json;
use vigil::case::Case;

#[test]
fn compatibility_is_opt_in_and_reaches_compile_and_model_lowering() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("design.sv"),
        r#"
module dut(input bit clk);
    localparam int N = 3;
    for (genvar i = 0; i < dut.N; i++) begin : lanes
        bit [i:0] value = 0;
    end
    Live: assert property (@(posedge clk) s_eventually 1'b1);
endmodule
"#,
    )
    .unwrap();
    let path = dir.path().join("case.json");
    let mut config =
        json!({"top":"dut", "files":["design.sv"], "targets":["Live"], "clocks":["clk"]});
    std::fs::write(&path, config.to_string()).unwrap();
    let strict = Case::read(&path).unwrap();
    let result = vigil::ffi::compile(&strict.request).unwrap();
    assert!(!result.ok);
    assert!(
        result
            .diagnostics
            .iter()
            .any(|d| d.contains("hierarchical name")),
        "{:?}",
        result.diagnostics
    );

    config["allow_hierarchical_const"] = json!(true);
    std::fs::write(&path, config.to_string()).unwrap();
    let compatible = Case::read(&path).unwrap();
    let result = vigil::ffi::compile(&compatible.request).unwrap();
    assert!(result.ok, "{:?}", result.diagnostics);
    let model = r#"(* vig_target="Live" *) module Proof;
        (* vig_node, vig_initial *) property All; 1'b1; endproperty
        (* vig_edge, vig_from="All", vig_to="All" *) property Step; 1'b1; endproperty
    endmodule"#;
    let loaded =
        vigil::frontend::lower_with_model(&compatible.request, model, "proof.sva").unwrap();
    let mut widths: Vec<_> = loaded
        .design
        .design
        .signals()
        .iter()
        .filter(|s| s.name == "value")
        .map(|s| match &s.ty {
            vigil::vir::VirType::PackedArray { range, .. } => {
                assert_eq!(range.right, 0);
                range.left + 1
            }
            ty => panic!("expected elaborated packed array, got {ty:?}"),
        })
        .collect();
    widths.sort();
    assert_eq!(widths, [1, 2, 3]);

    // Imported catalog descriptors reach exactly the same native option.
    let legacy = json!({"schema_version":1, "case_id":"compat", "top":"dut",
        "configuration":{"kind":"source_files", "parameters":{}},
        "inputs":{"files":["design.sv"]},
        "frontend":{"profile":"plain", "options":["--allow-hierarchical-const"], "defines":[], "include_dirs":[]},
        "targets":["Live"], "clocks":["clk"]});
    std::fs::write(&path, legacy.to_string()).unwrap();
    let imported = Case::read(&path).unwrap();
    assert!(vigil::ffi::compile(&imported.request).unwrap().ok);
    let mut legacy = legacy;
    legacy["frontend"]["options"] =
        json!(["--allow-hierarchical-const", "--ignore-unknown-modules"]);
    std::fs::write(&path, legacy.to_string()).unwrap();
    assert!(Case::read(&path).is_err());
}

#[test]
fn original_fifo_inputs_pass_compilation_without_rewriting_hierarchical_constants() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("benchmark/Liveness");
    let case = Case::read(&root.join("cases/LIV-000351/case.json")).unwrap();
    let result = vigil::ffi::compile(&case.request).unwrap();
    assert!(result.ok, "{:?}", result.diagnostics);
}
