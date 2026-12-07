use std::path::Path;
use vigil::case::{Case, Targets};
use vigil::frontend::lower;

const CONFIG: &str = r#"version = 1
[design]
top = "configured"
files = ["child.sv", "design.sv"]
defines = ["ENABLE_TARGETS"]
include_dirs = ["include"]
[design.parameters]
W = 9
[verify]
targets = ["Reach", "Safe"]
[[clock]]
signal = "clk"
"#;

fn inputs() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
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
    dir
}

fn read(dir: &Path, config: &str) -> Result<Case, String> {
    let path = dir.join("standalone.vigil.toml");
    std::fs::write(&path, config).unwrap();
    Case::read(&path)
}

#[test]
fn compilation_configuration_reaches_slang_and_all_selects_only_concurrent_assertions() {
    let dir = inputs();
    let case = read(dir.path(), CONFIG).unwrap();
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
fn manifest_identity_paths_and_clock_contract() {
    use vigil::symbolic::transition::{ClockEdges, ClockSpec};
    let dir = inputs();
    let config = format!(
        r#"{CONFIG}rate_inputs = ["ready"]
rate_edges = "both_edges"
[[clock]]
signal = "child"
[clock.interval]
reference = "clk"
min_edges = 1
max_edges = 3
initial_gap = 2
"#
    );
    let standalone = read(dir.path(), &config).unwrap();
    assert_eq!(standalone.id, "standalone");
    let [ClockSpec::Config(root), ClockSpec::Config(child)] = standalone.clocks.as_slice() else {
        panic!("expected two clock tables")
    };
    assert_eq!(root.rate_inputs, ["ready"]);
    assert_eq!(root.rate_edges, ClockEdges::BothEdges);
    assert_eq!(child.rate_edges, ClockEdges::Posedge);
    let interval = child.interval.as_ref().unwrap();
    assert_eq!(
        (
            interval.reference.as_str(),
            interval.min_edges,
            interval.max_edges,
            interval.initial_gap
        ),
        ("clk", 1, 3, Some(2))
    );
    assert_eq!(
        (interval.child_edges, interval.reference_edges),
        (ClockEdges::BothEdges, ClockEdges::BothEdges)
    );
    let catalog = dir.path().join("LIV-000001");
    std::fs::create_dir(&catalog).unwrap();
    let path = catalog.join("vigil.toml");
    std::fs::write(
        &path,
        config
            .replace("child.sv", "../child.sv")
            .replace("design.sv", "../design.sv")
            .replace("\"include\"", "\"../include\""),
    )
    .unwrap();
    let case = Case::read(&path).unwrap();
    assert_eq!(case.id, "LIV-000001");
    assert_eq!(case.request.source_files, standalone.request.source_files);
    assert_eq!(case.request.include_dirs, standalone.request.include_dirs);
}

#[test]
fn only_versioned_strict_manifests_are_accepted() {
    let dir = inputs();
    let legacy = dir.path().join("legacy.json");
    std::fs::write(&legacy, CONFIG).unwrap();
    assert!(
        Case::read(&legacy)
            .err()
            .unwrap()
            .contains("JSON case files are no longer supported")
    );
    for (from, to) in [
        ("version = 1", "version = 2"),
        ("version = 1", ""),
        (
            "version = 1",
            "version = 1\nunsupported_requirements = ['unmodeled reset']",
        ),
        ("version = 1", "version = 1\nassumptions = []"),
        ("[design]", "[design]\nunsupported = true"),
        ("[verify]", "[verify]\nunsupported = true"),
        ("[[clock]]", "[[clock]]\nunsupported = true"),
        (
            "signal = \"clk\"",
            "signal = 'clk'\n[clock.interval]\nreference = 'other'\nmin_edges = 1\nmax_edges = 2\nunknown = 3",
        ),
        (
            "signal = \"clk\"",
            "signal = 'clk'\n[initialization]\nkind = 'source'\nunknown = true",
        ),
        (
            "signal = \"clk\"",
            "signal = 'clk'\n[initialization]\nkind = 'sequence'\nsteps = [{ assume = '1', unknown = true }]",
        ),
        ("configured", " "),
        ("W = 9", "W = true"),
        ("W = 9", "W = 2.5"),
        ("W = 9", "W = [9]"),
        ("W = 9", "W = { value = 9 }"),
        ("W = 9", "bad-name = 9"),
        ("[\"child.sv\", \"design.sv\"]", "[]"),
        ("child.sv", "absent.sv"),
        ("[\"Reach\", \"Safe\"]", "[]"),
        ("[\"Reach\", \"Safe\"]", "'ALL'"),
        ("Safe", "Reach"),
    ] {
        let manifest = CONFIG.replace(from, to);
        assert!(read(dir.path(), &manifest).is_err(), "{manifest}");
    }
    let case = read(
        dir.path(),
        &CONFIG
            .replace("W = 9", "W = \"4'd9\" ")
            .replace("[\"Reach\", \"Safe\"]", "'all'"),
    )
    .unwrap();
    assert_eq!(case.request.parameters, ["W=4'd9"]);
    assert_eq!(
        case.targets
            .select(&lower(&case.request).unwrap().design)
            .unwrap(),
        ["Reach", "Safe"]
    );
}

#[test]
fn assertion_names_must_resolve_uniquely_across_scopes() {
    let dir = inputs();
    let case = read(
        dir.path(),
        &CONFIG
            .replace("configured", "duplicate")
            .replace("W = 9", "")
            .replace("[\"Reach\", \"Safe\"]", "['Shared']"),
    )
    .unwrap();
    let design = lower(&case.request).unwrap().design;
    assert!(case.targets.select(&design).is_err());
    assert!(Targets::All("all".into()).select(&design).is_err());
}
