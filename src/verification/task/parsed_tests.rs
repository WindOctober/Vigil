use super::*;
use crate::frontend::{Lowering, ParsedRtl};
use crate::initialization::Initialization;
use std::fs;

const RTL: &str = r#"`include "types.svh"
module dut #(parameter W=1)(input bit clk, input bit [W-1:0] q);
    function automatic bit rtl_unused(); return 1'b1; endfunction
    Goal: assert property (@(posedge clk) s_eventually (`READY(q)));
endmodule"#;
const LEMMAS: &str = r#"module Facts;
    (* vig_temporal_lemma *) property Ready; @(posedge clk) s_eventually q[0]; endproperty
endmodule"#;
const MODEL: &str = r#"(* vig_scope="dut",vig_target="Goal" *) module Proof;
    function automatic bit check_q(bit x); return !x; endfunction
    (* vig_observe="history",vig_of="pending" *) bit observed;
    (* vig_ghost *) bit g;
    (* vig_ghost_init,vig_on="g" *) property I; 1'b0; endproperty
    (* vig_ghost_next,vig_on="g" *) property N; g || observed; endproperty
    (* vig_node,vig_initial *) property All; check_q(q[0]) || g; endproperty
    (* vig_edge,vig_from="All",vig_to="All" *) property E; $past(q[0],1,,@(posedge clk)); endproperty
endmodule"#;

fn fixture() -> (tempfile::TempDir, CompileRequest) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dut.sv");
    fs::write(&path, RTL).unwrap();
    fs::write(dir.path().join("types.svh"), "`define READY(x) x[0]\n").unwrap();
    (
        dir,
        CompileRequest {
            source_files: vec![path.display().to_string()],
            top_modules: vec!["dut".into()],
            include_dirs: vec![],
            defines: vec![],
            parameters: vec!["W=2".into()],
            allow_hierarchical_const: false,
        },
    )
}

#[test]
fn bad_candidates_and_parallel_checks_cannot_replace_the_pinned_frontend() {
    let (dir, req) = fixture();
    let targets = vec!["Goal".into()];
    let init: Initialization = serde_json::from_str(
        r#"{"kind":"sequence","steps":[{"assume":"clk == 0"},{"assume":"clk == 1","hold":["q"]}]}"#,
    )
    .unwrap();
    let task = Task::from_configuration_with_lemmas(
        req.clone(),
        targets.clone(),
        Some((LEMMAS.into(), "lemmas.sva".into())),
        "Goal".into(),
        vec![],
        Default::default(),
        &init,
    )
    .unwrap();
    let Initialization::Sequence(seq) = init else {
        unreachable!()
    };
    let cold = |source: &str| {
        Lowering::for_targets(&targets)
            .with_lemmas(LEMMAS, "lemmas.sva")
            .startup(&req, source, "candidate.sva", &seq)
    };
    let variants = [
        MODEL.to_owned(),
        MODEL.replace("check_q(q[0])", "check_q(q[1])"),
    ];
    let expected = variants.each_ref().map(|s| cold(s).unwrap());
    fs::write(dir.path().join("dut.sv"), "module replacement; endmodule").unwrap();
    fs::remove_file(dir.path().join("types.svh")).unwrap();
    assert!(cold(MODEL).is_err());
    for i in 0..6 {
        let name = format!("absent_{i}");
        let (src, needle) = if i % 2 == 0 {
            (MODEL.replace("q[0]", &name), name.as_str())
        } else {
            (
                MODEL.replace("property All;", "property ;"),
                "candidate.sva",
            )
        };
        let error = task.lower(&src).unwrap_err();
        assert!(error.contains(needle), "{error}");
    }
    std::thread::scope(|s| {
        for i in 0..6 {
            let (src, (model, sequence)) = (&variants[i % 2], &expected[i % 2]);
            let task = &task;
            s.spawn(move || {
                let (got, init) = task.lower_bound(src).unwrap();
                assert_eq!(&got, model);
                assert!(Arc::ptr_eq(&got.rtl_design, &task.baseline.rtl_design));
                assert_eq!(init, InitialState::Sequence(Arc::new(sequence.clone())));
            });
        }
    });
}

#[test]
fn candidate_only_rtl_callee_must_not_disappear_behind_a_cached_snapshot() {
    let (_dir, req) = fixture();
    let targets = vec!["Goal".into()];
    let lowering = Lowering::for_targets(&targets);
    let parsed = ParsedRtl::new(&req).unwrap();
    let base = lowering
        .model_parsed(&parsed, MODEL, "candidate.sva")
        .unwrap();
    // Runtime predicates allow only proof-local helpers, but compile-time
    // vig_require can call an RTL function not otherwise selected by roots().
    let src = MODEL.replace(
        "endmodule",
        "(* vig_require *) property Config; rtl_unused(); endproperty endmodule",
    );
    let cached = lowering
        .model_parsed(&parsed, &src, "candidate.sva")
        .unwrap();
    assert_eq!(cached, lowering.model(&req, &src, "candidate.sva").unwrap());
    assert!(
        cached
            .rtl_design
            .functions()
            .iter()
            .any(|f| f.name == "rtl_unused")
    );
    assert_ne!(base.rtl_design, cached.rtl_design);
    let task = Task::new(
        req.clone(),
        "Goal".into(),
        InitialState::Auto,
        vec![],
        Default::default(),
    )
    .unwrap();
    assert!(
        task.lower(&src)
            .unwrap_err()
            .contains("fixed elaborated RTL changed")
    );
    let rejected = MODEL.replace("check_q(q[0])", "rtl_unused()");
    assert_eq!(
        task.lower(&rejected).unwrap_err(),
        lowering
            .model(&req, &rejected, "candidate.sva")
            .unwrap_err()
            .to_string()
    );
    assert_eq!(task.lower(MODEL).unwrap(), base);
}

#[test]
fn parameter_override_includes_are_pinned_too() {
    let (dir, mut req) = fixture();
    let width = dir.path().join("width.svh");
    fs::write(&width, "2\n").unwrap();
    req.parameters = vec![format!("W=`include \"{}\"\n", width.display())];
    let task = Task::new(
        req,
        "Goal".into(),
        InitialState::Auto,
        vec![],
        Default::default(),
    )
    .unwrap();
    let expected = task.lower(MODEL).unwrap();
    fs::remove_file(&width).unwrap();
    let other = dir.path().join("replacement.svh");
    fs::write(&other, "4\n").unwrap();
    std::os::unix::fs::symlink(other, width).unwrap();
    assert_eq!(task.lower(MODEL).unwrap(), expected);
}

#[test]
fn a_constant_requirement_does_not_hide_an_unsupported_rtl_function_body() {
    let (dir, req) = fixture();
    let src = MODEL.replace(
        "endmodule",
        "(* vig_require *) property Config; rtl_unused(); endproperty endmodule",
    );
    fs::write(
        dir.path().join("dut.sv"),
        RTL.replace("return 1'b1;", "forever return 1'b1;"),
    )
    .unwrap();
    let targets = vec!["Goal".into()];
    let lowering = Lowering::for_targets(&targets);
    let parsed = ParsedRtl::new(&req).unwrap();
    lowering
        .model_parsed(&parsed, MODEL, "candidate.sva")
        .unwrap();
    let error = lowering
        .model_parsed(&parsed, &src, "candidate.sva")
        .unwrap_err()
        .to_string();
    assert!(error.contains("Forever"), "{error}");
    assert_eq!(
        error,
        lowering
            .model(&req, &src, "candidate.sva")
            .unwrap_err()
            .to_string()
    );
}

#[test]
fn candidate_only_include_probes_do_not_accumulate_in_the_host_snapshot() {
    // Task rejects preprocessing even before calling the frontend. Exercise
    // the reusable lower-level interface (which does support it) directly.
    let (dir, req) = fixture();
    let parsed = ParsedRtl::new(&req).unwrap();
    let targets = vec!["Goal".into()];
    let lowering = Lowering::for_targets(&targets);
    lowering.design_parsed(&parsed).unwrap();
    let include = dir.path().join("candidate_only.svh");
    let src = format!("`include \"{}\"\n", include.display());
    let check = || lowering.model_parsed(&parsed, &src, "candidate.sva");
    assert!(check().is_err());
    fs::write(&include, MODEL).unwrap();
    assert_eq!(
        check().unwrap(),
        lowering.model(&req, &src, "candidate.sva").unwrap()
    );
    fs::remove_file(include).unwrap();
    assert!(check().is_err());
}
