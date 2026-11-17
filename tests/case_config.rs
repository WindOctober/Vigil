use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use vigil::case::{Case, Targets};
use vigil::frontend::lower;

struct Inputs(PathBuf);

impl Inputs {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "vigil-case-config-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&root).unwrap();
        std::fs::create_dir(root.join("include")).unwrap();
        std::fs::write(root.join("include/width.svh"), "`define TEST_WIDTH 9\n").unwrap();
        std::fs::write(
            root.join("child.sv"),
            "module child; logic clk, ready; Shared: assert property (@(posedge clk) ready); endmodule",
        )
        .unwrap();
        std::fs::write(
            root.join("design.sv"),
            r#"
`include "width.svh"
module configured #(parameter int W = 2)(input logic clk, ready);
`ifdef ENABLE_TARGETS
    if (W == `TEST_WIDTH) begin : selected
        Reach: assert property (@(posedge clk) s_eventually ready);
        Safe: assert property (@(posedge clk) ready);
        Premise: assume property (@(posedge clk) ready);
        Seen: cover property (@(posedge clk) ready);
    end
`endif
    always_comb Immediate: assert (ready);
endmodule
module duplicate(input logic clk, ready);
    if (1) begin : a
        Shared: assert property (@(posedge clk) ready);
    end
    if (1) begin : b
        Shared: assert property (@(posedge clk) ready);
    end
endmodule
"#,
        )
        .unwrap();
        Self(root)
    }

    fn config(&self) -> Value {
        json!({
            "schema_version":1, "case_id":"config-regression", "top":"configured",
            "configuration":{"kind":"source_files", "parameters":{"W":9}},
            "frontend":{"profile":"plain", "options":[], "defines":["ENABLE_TARGETS"],
                "include_dirs":["include"]},
            "inputs":{"files":["child.sv","design.sv"]},
            "targets":["Reach", "Safe"], "clocks":["clk"]
        })
    }

    fn read(&self, config: &Value) -> Result<Case, String> {
        let path = self.0.join("case.json");
        std::fs::write(&path, config.to_string()).unwrap();
        Case::read(&path)
    }
}

impl Drop for Inputs {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn compilation_configuration_reaches_slang_and_all_selects_only_concurrent_assertions() {
    let inputs = Inputs::new();
    let case = inputs.read(&inputs.config()).unwrap();
    let loaded = lower(&case.request).unwrap();
    assert_eq!(
        case.targets.select(&loaded.design).unwrap(),
        ["Reach", "Safe"]
    );
    assert_eq!(
        Targets::All("all".into()).select(&loaded.design).unwrap(),
        ["Reach", "Safe"]
    );
    assert_eq!(
        Targets::Named(vec!["Safe".into(), "Reach".into()])
            .select(&loaded.design)
            .unwrap(),
        ["Safe", "Reach"]
    );
    for name in ["Premise", "Seen", "Immediate", "Missing"] {
        assert!(
            Targets::Named(vec![name.into()])
                .select(&loaded.design)
                .is_err(),
            "{name}"
        );
    }
    let mut no_define = case.request;
    no_define.defines.clear();
    let loaded = lower(&no_define).unwrap();
    assert!(Targets::All("all".into()).select(&loaded.design).is_err());
}

#[test]
fn catalog_paths_and_standalone_paths_resolve_to_the_same_compilation_inputs() {
    let inputs = Inputs::new();
    let config = inputs.config();
    let standalone = inputs.read(&config).unwrap();
    let directory = inputs.0.join("cases/LIV-000001");
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("case.json");
    std::fs::write(&path, config.to_string()).unwrap();
    let catalog = Case::read(&path).unwrap();
    assert_eq!(
        standalone.request.source_files,
        catalog.request.source_files
    );
    assert_eq!(
        standalone.request.include_dirs,
        catalog.request.include_dirs
    );
    assert!(
        catalog
            .request
            .source_files
            .iter()
            .all(|p| Path::new(p).is_absolute())
    );
}

#[test]
fn target_metadata_fallback_and_explicit_selection_are_deterministic() {
    let inputs = Inputs::new();
    let mut config = inputs.config();
    config.as_object_mut().unwrap().remove("targets");
    config["target"] = json!({"label":"Safe"});
    let case = inputs.read(&config).unwrap();
    let design = lower(&case.request).unwrap().design;
    assert_eq!(case.targets.select(&design).unwrap(), ["Safe"]);
    config["targets"] = json!(["Reach"]);
    assert_eq!(
        inputs
            .read(&config)
            .unwrap()
            .targets
            .select(&design)
            .unwrap(),
        ["Reach"]
    );
    for invalid in [
        json!([]),
        json!(["Reach", "Reach"]),
        json!([""]),
        json!("ALL"),
        json!(42),
    ] {
        config["targets"] = invalid;
        assert!(inputs.read(&config).is_err(), "{config}");
    }
    config.as_object_mut().unwrap().remove("targets");
    config.as_object_mut().unwrap().remove("target");
    assert!(inputs.read(&config).is_err());
}

#[test]
fn unsupported_or_unenforced_configuration_is_not_silently_accepted() {
    let inputs = Inputs::new();
    for (pointer, value) in [
        ("/schema_version", json!(2)),
        ("/configuration/kind", json!("monitor")),
        ("/configuration/parameters/W", json!(true)),
        ("/frontend/options", json!(["--ignored"])),
        ("/frontend/profile", json!("custom")),
        ("/inputs/files", json!([])),
        ("/inputs/files", json!(["missing.sv"])),
        ("/top", json!("")),
    ] {
        let mut config = inputs.config();
        *config.pointer_mut(pointer).unwrap() = value;
        assert!(inputs.read(&config).is_err(), "{config}");
    }
    for (key, value) in [
        ("assumptions", json!([{"label":"NotExecutable"}])),
        ("build", json!({"required_harness":["reset"]})),
        ("certificate", json!("model.sva")),
        ("unexpected", json!(true)),
    ] {
        let mut config = inputs.config();
        config[key] = value;
        assert!(inputs.read(&config).is_err(), "{config}");
    }
    let mut config = inputs.config();
    config["inputs"]["task_files"] = json!(["environment.sva"]);
    assert!(inputs.read(&config).is_err());
    config = inputs.config();
    config["frontend"]["top_parameters"] = json!({"W":1});
    assert!(inputs.read(&config).is_err());
}

#[test]
fn assertion_names_must_resolve_uniquely_across_scopes() {
    let inputs = Inputs::new();
    let mut config = inputs.config();
    config["top"] = json!("duplicate");
    config["configuration"]["parameters"] = json!({});
    config["targets"] = json!(["Shared"]);
    let case = inputs.read(&config).unwrap();
    let design = lower(&case.request).unwrap().design;
    assert!(case.targets.select(&design).is_err());
    assert!(Targets::All("all".into()).select(&design).is_err());
}
