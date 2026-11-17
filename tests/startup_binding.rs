use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model, lower_with_startup};
use vigil::initialization::{Boundary, ResolvedSequence, Sequence};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::transition::{InitialOptions, TransitionSystem, Uninitialized};

const RTL: &str = r#"
module dut(input logic clk, rst_n, input logic [3:0] seed);
    logic [3:0] q;
    always @(posedge clk) if (!rst_n) q <= seed;
endmodule
"#;
const PROOF: &str = r#"module Proof;
    (* vig_node, vig_initial *) property Ready; q <= 4'd10; endproperty
    (* vig_edge, vig_from="Ready", vig_to="Ready" *) property Stay; 1'b1; endproperty
endmodule"#;

fn request(directory: &std::path::Path, source: &str, tops: &[&str]) -> CompileRequest {
    let path = directory.join("design.sv");
    std::fs::write(&path, source).unwrap();
    CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: tops.iter().map(|s| (*s).into()).collect(),
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        allow_hierarchical_const: false,
    }
}

fn sequence() -> Sequence {
    Sequence {
        scope: None,
        uninitialized: Uninitialized::SymbolicBits,
        steps: [
            "clk == 0 && rst_n == 0 && seed <= 4'd10",
            "clk == 1 && rst_n == 0",
            "clk == 0 && rst_n == 0",
            "clk == 0 && rst_n == 1",
        ]
        .into_iter()
        .map(|assume| Boundary {
            assume: assume.into(),
            hold: vec![],
        })
        .collect(),
    }
}

fn check(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let answer = Portfolio::new(config)
            .unwrap()
            .check(&Query::new(assertions, &[]).unwrap())
            .unwrap();
        assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
    }
}

fn initial(loaded: &LoweredModel, sequence: &ResolvedSequence) -> (TransitionSystem, BoolTerm) {
    let mut expressions = loaded.graph.state_expressions();
    expressions.extend_from_slice(&sequence.predicates);
    let mut system =
        TransitionSystem::with_expressions(&loaded.design.design, &expressions).unwrap();
    // These tests exercise the existing expression-based executor without holds.
    assert!(sequence.holds.iter().all(Vec::is_empty));
    let initial = system
        .initial_state(
            &loaded.design.design,
            &InitialOptions {
                uninitialized: sequence.uninitialized,
                sequence: sequence.predicates.clone(),
                stable_event_inputs: true,
                ..Default::default()
            },
        )
        .unwrap();
    (system, initial.predicate)
}

#[test]
fn bound_startup_drives_the_existing_rtl_relation_without_becoming_a_premise() {
    let directory = tempfile::tempdir().unwrap();
    let request = request(directory.path(), RTL, &["dut"]);
    let baseline = lower_with_model(&request, PROOF, "proof.sva").unwrap();
    let (loaded, resolved) = lower_with_startup(&request, PROOF, "proof.sva", &sequence()).unwrap();
    assert_eq!(
        loaded.design.design.signals(),
        baseline.design.design.signals()
    );
    assert_eq!(
        loaded.design.design.processes(),
        baseline.design.design.processes()
    );
    assert_eq!(
        loaded.design.design.properties(),
        baseline.design.design.properties()
    );
    assert!(loaded.graph.contract().assumptions.is_empty());

    let (mut system, initialized) = initial(&loaded, &resolved);
    let ready = system
        .formula
        .is_true(system.pre_expressions[&loaded.graph.nodes()[0].predicate].clone());
    let wrong = system.formula.not(ready);
    check(std::slice::from_ref(&initialized), Status::Sat);
    check(&[initialized, wrong.clone()], Status::Unsat);

    // Loading the predicates alone must not restrict source initialization.
    let unconstrained = system
        .initial_state(
            &loaded.design.design,
            &InitialOptions {
                uninitialized: Uninitialized::SymbolicBits,
                ..Default::default()
            },
        )
        .unwrap();
    check(&[unconstrained.predicate, wrong], Status::Sat);

    // Removing the rising edge leaves q unconstrained, despite asserted reset.
    let mut no_edge = sequence();
    no_edge.steps[1].assume = "clk == 0 && rst_n == 0".into();
    let (loaded, resolved) = lower_with_startup(&request, PROOF, "proof.sva", &no_edge).unwrap();
    let (mut system, initialized) = initial(&loaded, &resolved);
    let ready = system
        .formula
        .is_true(system.pre_expressions[&loaded.graph.nodes()[0].predicate].clone());
    let wrong = system.formula.not(ready);
    check(&[initialized, wrong], Status::Sat);
}

#[test]
fn startup_scope_is_distinct_from_proof_scope_and_holds_resolve_to_rtl_inputs() {
    let directory = tempfile::tempdir().unwrap();
    let source = "module A(input bit a, b); B left(.x(a)); B right(.x(b)); endmodule module B(input bit x); endmodule";
    let request = request(directory.path(), source, &["A"]);
    let proof = "(* vig_scope=\"A.left\" *) module Proof; (* vig_node, vig_initial *) property N; x; endproperty endmodule";
    let mut sequence = sequence();
    sequence.scope = Some("A.right".into());
    sequence.steps.truncate(2);
    for step in &mut sequence.steps {
        step.assume = "x".into();
    }
    sequence.steps[1].hold = vec!["a".into(), "b".into()];
    let (loaded, resolved) = lower_with_startup(&request, proof, "proof.sva", &sequence).unwrap();
    let design = &loaded.design.design;
    for (id, name) in resolved.holds[1].iter().zip(["a", "b"]) {
        assert_eq!(design.signal(*id).name, name);
        assert!(design.top_input_signals().any(|input| input == *id));
    }
    let mut expressions = loaded.graph.state_expressions();
    expressions.extend_from_slice(&resolved.predicates);
    let mut system = TransitionSystem::with_expressions(design, &expressions).unwrap();
    let a = system
        .formula
        .is_true(system.pre_expressions[&loaded.graph.nodes()[0].predicate].clone());
    let b = system
        .formula
        .is_true(system.pre_expressions[&resolved.predicates[0]].clone());
    let not_a = system.formula.not(a);
    check(&[b, not_a], Status::Sat);
}

#[test]
fn startup_rejects_invalid_expressions_scopes_and_hold_targets() {
    let directory = tempfile::tempdir().unwrap();
    let request = request(directory.path(), RTL, &["dut"]);
    for expression in [
        "",
        "missing == 0",
        "seed",
        "$past(seed) == 0",
        "s_eventually (seed == 0)",
        "(seed = 0) == 0",
        "1'b1 || ((seed = 0) == 0)",
        "1; endproperty",
        "`M",
    ] {
        let mut sequence = sequence();
        sequence.steps[0].assume = expression.into();
        assert!(
            lower_with_startup(&request, PROOF, "proof.sva", &sequence).is_err(),
            "{expression}"
        );
    }
    for name in ["q", "missing"] {
        let mut sequence = sequence();
        sequence.steps[1].hold = vec![name.into()];
        assert!(
            lower_with_startup(&request, PROOF, "proof.sva", &sequence).is_err(),
            "{name}"
        );
    }
    let mut bad = sequence();
    bad.steps[0].hold = vec!["seed".into()];
    assert!(lower_with_startup(&request, PROOF, "proof.sva", &bad).is_err());
    bad = sequence();
    bad.scope = Some("missing".into());
    assert!(lower_with_startup(&request, PROOF, "proof.sva", &bad).is_err());

    // A proof-local helper cannot supply a dependency to trusted startup inputs.
    let proof = PROOF.replace(
        "module Proof;",
        "module Proof; function automatic bit helper(); return 1'b1; endfunction",
    );
    bad = sequence();
    bad.steps[0].assume = "helper()".into();
    assert!(lower_with_startup(&request, &proof, "proof.sva", &bad).is_err());
}
