use vigil::ffi::CompileRequest;
use vigil::frontend::{self, LoweredDesign, LoweredModel};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::State;
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::transition::TransitionSystem;
use vigil::vir::*;

fn with_source<T>(source: &str, f: impl FnOnce(&CompileRequest) -> T) -> T {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    f(&CompileRequest {
        source_files: vec![path.to_string_lossy().into_owned()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        top_modules: vec!["dut".into()],
    })
}

fn lower(source: &str) -> LoweredDesign {
    with_source(source, |r| frontend::lower(r).unwrap())
}

fn signal(design: &Design, path: &str) -> SignalId {
    State::arbitrary(design)
        .unwrap()
        .resolve_signal(path)
        .unwrap()
}

fn expr(design: &mut Design, signal: SignalId) -> ExprId {
    design.add_expr(Expr {
        kind: ExprKind::Signal(signal),
        ty: design.signal(signal).ty.clone(),
        source: None,
    })
}

fn solver(backend: Backend) -> Portfolio {
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    config.backends = vec![backend];
    Portfolio::new(config).unwrap()
}

fn prove(system: &mut TransitionSystem, premises: Vec<BoolTerm>, conclusion: BoolTerm) {
    let mut counterexample = premises.clone();
    counterexample.push(system.formula.not(conclusion));
    for backend in Backend::ALL {
        for (assertions, expected) in [(&premises, Status::Sat), (&counterexample, Status::Unsat)] {
            let result = solver(backend)
                .check(&Query::new(assertions, &[]).unwrap())
                .unwrap();
            assert_eq!(result.status, expected, "{backend:?}: {result:?}");
        }
    }
}

#[test]
fn connected_inputs_and_outputs_preserve_casts_and_instance_local_storage() {
    let mut d = lower(
        r#"
        module leaf #(parameter W=4)(input logic clk, input logic signed [W-1:0] data,
                                    output logic signed [W-1:0] q);
            always @(posedge clk) q <= data;
        endmodule
        module dut(input logic clk, input logic [3:0] data,
                   output wire signed [7:0] wide, output wire [1:0] narrow,
                   output wire signed [3:0] other);
            leaf a(.clk(clk), .data(data), .q(wide));
            leaf #(.W(3)) b(clk, ~data[2:0], narrow);
            leaf c(.clk(clk), .data(~data), .q(other));
        endmodule
    "#,
    )
    .design;
    let a = signal(&d, "dut.a.q");
    let b = signal(&d, "dut.b.q");
    let c = signal(&d, "dut.c.q");
    let wide = signal(&d, "dut.wide");
    let narrow = signal(&d, "dut.narrow");
    let wide_expr = expr(&mut d, wide);
    let narrow_expr = expr(&mut d, narrow);
    let mut system = TransitionSystem::with_expressions(&d, &[wide_expr, narrow_expr]).unwrap();
    system.schedule_clocks(&d, &["clk".into()]).unwrap();
    assert!(
        system
            .inputs
            .iter()
            .all(|i| d.top_input_signals().any(|id| id == i.signal))
    );
    let clk = system
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "clk")
        .unwrap()
        .clone();
    let data = system
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "data")
        .unwrap()
        .clone();
    let qa = system
        .updates
        .iter()
        .find(|u| u.signal == a)
        .unwrap()
        .after
        .clone();
    let qb = system
        .updates
        .iter()
        .find(|u| u.signal == b)
        .unwrap()
        .after
        .clone();
    let qc = system
        .updates
        .iter()
        .find(|u| u.signal == c)
        .unwrap()
        .after
        .clone();
    let f = &mut system.formula;
    let zero = f.logic_known(1, 0, false);
    let one = f.logic_known(1, 1, false);
    let value = f.logic_known(4, 15, false);
    let premises = vec![
        system.relation.clone(),
        f.same_value(clk.before, zero),
        f.same_value(clk.sampled, one),
        f.same_value(data.sampled, value),
    ];
    let mut conclusion = f.boolean(true);
    for (value, expected) in [
        (qa, 15),
        (qb, 0),
        (qc, 0),
        (system.post_expressions[&wide_expr].clone(), 255),
        (system.post_expressions[&narrow_expr].clone(), 0),
    ] {
        let constant = f.logic_known(value.width(), expected, value.signed());
        let equal = f.same_value(value, constant);
        conclusion = f.and(conclusion, equal);
    }
    prove(&mut system, premises, conclusion);
}

const DESIGN: &str = r#"
module core(input bit clk, rst_n, output bit [2:0] remaining);
    always @(posedge clk or negedge rst_n)
        if (!rst_n) remaining <= 3;
        else if (remaining != 0) remaining <= remaining - 1'b1;
endmodule
module monitor(input bit clk, rst_n, input bit [2:0] remaining);
    bit seen = 0;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) seen <= 0;
        else seen <= remaining == 0;
    default clocking cb @(posedge clk); endclocking
    default disable iff (!rst_n);
    Response: assert property (s_eventually (remaining == 0));
endmodule
module middle(input bit clk, rst_n, output bit [2:0] remaining);
    core u(.*);
endmodule
module dut(input bit clk, rst_n, output bit [2:0] remaining);
    middle m(.*);
endmodule
bind core monitor mon(.*);
"#;

const PROOF: &str = r#"(* vig_scope="dut.m.u.mon", vig_target="Response" *) module Proof;
    (* vig_node, vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
    (* vig_rank, vig_region="Any" *) property Distance; remaining; endproperty
endmodule"#;

fn model(source: &str) -> LoweredModel {
    with_source(source, |r| {
        frontend::lower_with_model(r, PROOF, "proof.sva").unwrap()
    })
}

#[test]
fn bound_monitors_share_rtl_inputs_and_clocks_but_keep_their_own_state() {
    let loaded = model(DESIGN);
    let d = &loaded.design.design;
    let mut system =
        vigil::liveness::prepare(d, &loaded.graph, &["clk".into()], Default::default()).unwrap();
    let child_q = signal(d, "dut.m.u.remaining");
    let seen = signal(d, "dut.m.u.mon.seen");
    let reset = vigil::initialization::Initialization::Reset {
        signal: "rst_n".into(),
        active_level: 0,
    }
    .resolve(d)
    .unwrap();
    assert!(system.updates.iter().any(|u| u.signal == child_q));
    assert!(system.updates.iter().any(|u| u.signal == seen));
    assert!(
        system
            .inputs
            .iter()
            .all(|i| d.top_input_signals().any(|id| id == i.signal))
    );
    // The monitor samples the old DUT register, not its concurrently updated value.
    let q = system
        .updates
        .iter()
        .find(|u| u.signal == child_q)
        .unwrap()
        .before
        .clone();
    let observed = system
        .updates
        .iter()
        .find(|u| u.signal == seen)
        .unwrap()
        .after
        .clone();
    let mut premises = vec![system.relation.clone()];
    let f = &mut system.formula;
    for input in &system.inputs {
        let one = f.logic_known(1, 1, false);
        premises.push(f.same_value(input.sampled.clone(), one));
        if d.signal(input.signal).name == "clk" {
            let zero = f.logic_known(1, 0, false);
            premises.push(f.same_value(input.before.clone(), zero));
        }
    }
    let zero = f.logic_known(3, 0, false);
    let was_zero = f.binary_logic(BinaryOp::Equal, q, zero).unwrap();
    let expected = f.same_value(observed, was_zero);
    prove(&mut system, premises, expected);
    for backend in Backend::ALL {
        // This checks the bound monitor's transition coverage, independent of
        // a liveness rule for cancelling attempts during a later reset.
        let report = vigil::verification::verify(
            d,
            &loaded.graph,
            reset.clone(),
            &["clk".into()],
            Default::default(),
            &solver(backend),
        )
        .unwrap();
        assert_eq!(
            report.verdict,
            vigil::verification::Verdict::Proven,
            "{backend:?}: {report:?}"
        );
    }
    let broken = model(&DESIGN.replace("remaining <= remaining - 1'b1", "remaining <= remaining"));
    let report = vigil::liveness::verify(
        &broken.design.design,
        &broken.graph,
        vigil::initialization::Initialization::Reset {
            signal: "rst_n".into(),
            active_level: 0,
        }
        .resolve(&broken.design.design)
        .unwrap(),
        &["clk".into()],
        Default::default(),
        &solver(Backend::Z3),
    )
    .unwrap();
    assert_eq!(
        report.verdict,
        vigil::liveness::Verdict::CertificateRejected
    );
}

#[test]
fn hierarchy_does_not_silently_admit_bidirectional_open_or_derived_clock_connections() {
    for source in [
        "module child(inout wire x); endmodule module dut(inout wire x); child u(x); endmodule",
        "module child(input logic x); endmodule module dut; child u(); endmodule",
    ] {
        assert!(with_source(source, frontend::lower).is_err());
    }
    let loaded = lower(
        "module child(input bit clk, output bit q); always @(posedge clk) q <= !q; endmodule module dut(input bit clk, output wire q); child u(!clk, q); endmodule",
    );
    assert!(TransitionSystem::from_design(&loaded.design).is_err());
}

#[test]
fn original_fifo_bind_and_hierarchical_references_lower_without_source_rewriting() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("benchmark/Liveness");
    let files = [
        "autosva/upstream/quickstart/fifo.v",
        "autosva/upstream/ft_fifo/sva/fifo_prop.sv",
        "cases/LIV-000351/bind.sv",
    ];
    let request = CompileRequest {
        source_files: files
            .iter()
            .map(|p| root.join(p).to_string_lossy().into_owned())
            .collect(),
        allow_hierarchical_const: true,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        top_modules: vec!["fifo".into()],
    };
    let proof = r#"(* vig_scope="fifo.u_vigil_fifo_sva", vig_target="as__fifo_transid_eventual_response" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
    endmodule"#;
    let loaded = frontend::lower_with_model(&request, proof, "proof.sva").unwrap();
    let d = &loaded.design.design;
    let top_clock = signal(d, "fifo.clk");
    let monitor_clock = signal(d, "fifo.u_vigil_fifo_sva.clk");
    assert_eq!(d.resolve_input_alias(monitor_clock), Some(top_clock));
    assert!(
        d.instances()
            .iter()
            .find(|i| d.scope(i.scope).name == "u_vigil_fifo_sva")
            .unwrap()
            .ports
            .iter()
            .all(|p| matches!(p.connection, Some(PortConnection::Input(_))))
    );
}

#[test]
fn port_conversions_preserve_four_state_bits_and_apply_two_state_coercion() {
    let mut d = lower(
        r#"
        module child(input bit [1:0] data, output bit [1:0] q);
            assign q = data;
        endmodule
        module dut(input logic [3:0] data, output wire [1:0] q,
                   output wire [3:0] untouched, output wire observed);
            child u(data, q);
            assign untouched = data;
            assign observed = u.q === q;
        endmodule
    "#,
    )
    .design;
    let q = signal(&d, "dut.q");
    let untouched = signal(&d, "dut.untouched");
    let observed = signal(&d, "dut.observed");
    let q = expr(&mut d, q);
    let untouched = expr(&mut d, untouched);
    let observed = expr(&mut d, observed);
    let mut system = TransitionSystem::with_options(
        &d,
        &[q, untouched, observed],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let data = system
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "data")
        .unwrap()
        .clone();
    let f = &mut system.formula;
    let bits = BitVector {
        width: BitWidth::new(4).unwrap(),
        value: vec![0b1001],
        x_mask: vec![0b0100],
        z_mask: vec![0b0010],
    };
    let actual = f.logic_constant(&bits, &d.signal(data.signal).ty).unwrap();
    let premise = f.same_value(data.sampled, actual.clone());
    let preserved = f.same_value(system.post_expressions[&untouched].clone(), actual);
    let expected = f.logic_known(2, 1, false);
    let coerced = f.same_value(system.post_expressions[&q].clone(), expected);
    let connected = f.is_true(system.post_expressions[&observed].clone());
    let conclusion = f.and(preserved, coerced);
    let conclusion = f.and(conclusion, connected);
    prove(&mut system, vec![premise], conclusion);
}
