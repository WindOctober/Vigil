use vigil::ffi::CompileRequest;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::TransitionSystem;
use vigil::vir::{BitVector, BitWidth, Design, VirType};

fn load(source: &str) -> Design {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    vigil::frontend::lower(&CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["test".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    })
    .unwrap()
    .design
}

fn value(s: &TransitionSystem, d: &Design, name: &str, after: bool) -> Logic {
    if let Some(i) = s.inputs.iter().find(|i| d.signal(i.signal).name == name) {
        if after {
            i.sampled.clone()
        } else {
            i.before.clone()
        }
    } else {
        let u = s
            .updates
            .iter()
            .find(|u| d.signal(u.signal).name == name)
            .unwrap();
        if after {
            u.after.clone()
        } else {
            u.before.clone()
        }
    }
}

// Values use canonical (value, X mask, Z mask), not the implementation's rails.
fn row(
    s: &mut TransitionSystem,
    d: &Design,
    inputs: &[(&str, bool, u64, u64, u64)],
    outputs: &[(&str, u64, u64, u64)],
) {
    let mut premises = vec![s.relation.clone()];
    for &(name, after, bits, x, z) in inputs {
        let v = value(s, d, name, after);
        let ty = VirType::Integral {
            width: BitWidth::new(v.width()).unwrap(),
            signed: v.signed(),
            four_state: true,
        };
        let c = s
            .formula
            .logic_constant(
                &BitVector {
                    width: BitWidth::new(v.width()).unwrap(),
                    value: vec![bits],
                    x_mask: vec![x],
                    z_mask: vec![z],
                },
                &ty,
            )
            .unwrap();
        premises.push(s.formula.same_value(v, c));
    }
    let mut conclusion = s.formula.boolean(true);
    for &(name, bits, x, z) in outputs {
        let v = value(s, d, name, true);
        let ty = VirType::Integral {
            width: BitWidth::new(v.width()).unwrap(),
            signed: v.signed(),
            four_state: true,
        };
        let c = s
            .formula
            .logic_constant(
                &BitVector {
                    width: BitWidth::new(v.width()).unwrap(),
                    value: vec![bits],
                    x_mask: vec![x],
                    z_mask: vec![z],
                },
                &ty,
            )
            .unwrap();
        let eq = s.formula.same_value(v, c);
        conclusion = s.formula.and(conclusion, eq);
    }
    let mut counterexample = premises.clone();
    counterexample.push(s.formula.not(conclusion));
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (assertions, expected) in [(&premises, Status::Sat), (&counterexample, Status::Unsat)] {
            let answer = solver.check(&Query::new(assertions, &[]).unwrap()).unwrap();
            assert_eq!(
                answer.status, expected,
                "{backend:?}: {inputs:?} -> {outputs:?}"
            );
        }
    }
}

#[test]
fn overlapping_nbas_override_only_their_bits_after_blocking_execution() {
    let d = load(
        r#"module test(input logic clk, en, input logic [3:0] data);
        logic [7:0] q, r, observed;
        always @(posedge clk) begin
            q <= 8'haa;
            q[3:0] <= data;
            q[5:2] <= 4'b0011;
            if (en) q[7] <= 0;
            q = '1;
            observed <= q;
            r[3:0] <= data;
            if (en) r[5:4] <= 2'b01;
            r = 8'hf0;
            r[7] = 0;
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    for (en, x, q, r) in [(0, 0, 0x8d, 0x79), (1, 0, 0x0d, 0x59), (0, 1, 0x8d, 0x79)] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("en", true, en, x, 0),
                ("data", true, 9, 0, 0),
            ],
            &[("q", q, 0, 0), ("r", r, 0, 0), ("observed", 255, 0, 0)],
        );
    }
}

#[test]
fn dynamic_targets_capture_indices_and_ignore_unknown_or_out_of_range_bits() {
    let d = load(
        r#"module test(input logic clk, input logic [2:0] selected);
        logic [2:0] index;
        logic [3:0] q, r;
        always @(posedge clk) begin
            index = selected;
            q[index] <= 0;
            index = 0;
            q[0] <= 0;
            r[selected +: 3] <= 3'b101;
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    for (index, x, z, q, r) in [
        (0, 0, 0, 14, 5),
        (1, 0, 0, 12, 10),
        (3, 0, 0, 6, 8),
        (7, 0, 0, 14, 0),
        (0, 7, 0, 14, 0),
        (0, 0, 7, 14, 0),
    ] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("selected", true, index, x, z),
                ("q", false, 15, 0, 0),
                ("r", false, 0, 0, 0),
            ],
            &[("q", q, 0, 0), ("r", r, 0, 0), ("index", 0, 0, 0)],
        );
    }
}

#[test]
fn negative_ascending_ranges_and_four_state_payloads_keep_unwritten_bits() {
    let d = load(
        r#"module test(input logic clk);
        logic [-1:2] q;
        logic [7:0] r;
        always @(posedge clk) begin
            q[-1] <= 1;
            q[0 +: 2] <= 2'b10;
            q[2] <= 0;
            r[5:2] <= 4'b1xz0;
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("q", false, 0, 0, 0),
            ("r", false, 0xc3, 0, 0),
        ],
        &[("q", 12, 0, 0), ("r", 0xe3, 16, 8)],
    );
}

#[test]
fn generated_processes_merge_disjoint_packed_slices_without_clobbering_neighbors() {
    let d = load(
        r#"module test(input logic clk, input logic [3:0] enable, input logic [7:0] data);
        logic [3:0][7:0] bank;
        for (genvar j=0; j<4; j++) begin : g
            always @(posedge clk) if (enable[j]) bank[j] <= data;
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("enable", true, 5, 0, 0),
            ("data", true, 0xa5, 0, 0),
            ("bank", false, 0x12345678, 0, 0),
        ],
        &[("bank", 0x12a556a5, 0, 0)],
    );
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 1, 0, 0),
            ("clk", true, 0, 0, 0),
            ("enable", true, 15, 0, 0),
            ("data", true, 0, 0, 0),
            ("bank", false, 0x12345678, 0, 0),
        ],
        &[("bank", 0x12345678, 0, 0)],
    );
}

#[test]
fn combinational_and_initial_partial_writes_require_no_new_storage_encoding() {
    let mut d = load(
        r#"module test(input logic [3:0] data);
        logic [7:0] q = 8'h80;
        logic [7:0] comb;
        initial begin q[3:0] = 4'h5; q[5:4] = 2'b10; end
        always_comb begin comb[3:0] = data; comb[7:4] = ~data; end
    endmodule"#,
    );
    let comb = d.signals().iter().find(|s| s.name == "comb").unwrap().id;
    let expression = d.add_expr(vigil::vir::Expr {
        kind: vigil::vir::ExprKind::Signal(comb),
        ty: d.signal(comb).ty.clone(),
        source: None,
    });
    let mut s = TransitionSystem::with_expressions(&d, &[expression]).unwrap();
    let initial = s.initial_state(&d, &Default::default()).unwrap();
    let q = value(&s, &d, "q", false);
    let expected = s.formula.logic_known(8, 0xa5, false);
    let equal = s.formula.same_value(q, expected);
    let wrong = s.formula.not(equal);
    let data = value(&s, &d, "data", true);
    let data_value = s.formula.logic_known(4, 3, false);
    let input = s.formula.same_value(data, data_value);
    let expected = s.formula.logic_known(8, 0xc3, false);
    let equal = s
        .formula
        .same_value(s.expressions[&expression].clone(), expected);
    let bad_comb = s.formula.not(equal);
    for assertions in [vec![initial.predicate, wrong], vec![input, bad_comb]] {
        let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
        assert_eq!(
            solver
                .check(&Query::new(&assertions, &[]).unwrap())
                .unwrap()
                .status,
            Status::Unsat
        );
    }
}

#[test]
fn concatenated_targets_and_automatic_local_slices_preserve_bit_order_and_conversion() {
    let d = load(
        r#"module test(input logic clk);
        logic [7:0] q, observed;
        bit [3:0] two;
        always @(posedge clk) begin
            automatic logic [7:0] local_value = 8'ha5;
            local_value[5:2] = 4'b0011;
            observed <= local_value;
            {q[7:4], two[3:2], q[1:0]} <= 8'b1010xz11;
        end
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("q", false, 0x08, 0, 0),
            ("two", false, 15, 0, 0),
        ],
        &[
            ("q", 0xab, 0, 0),
            ("two", 3, 0, 0),
            ("observed", 0x8d, 0, 0),
        ],
    );
}

#[test]
fn overlapping_processes_and_combinational_read_before_write_are_rejected() {
    for body in [
        "always @(posedge clk) {q[3:0], q[4:2]} <= 0;",
        "always @(posedge clk) q[3:0] <= data; always @(posedge clk) q[4:2] <= 0;",
        "always @(posedge clk) q[index] <= 0; always @(posedge clk) q[0] <= 1;",
        "always_comb begin q[3:0] = data; r = q; q[7:4] = data; end",
    ] {
        let d = load(&format!(
            "module test(input logic clk, input logic [3:0] data, input logic [2:0] index); logic [7:0] q,r; {body} endmodule"
        ));
        assert!(TransitionSystem::from_design(&d).is_err(), "{body}");
    }
}

#[test]
fn incomplete_combinational_slices_preserve_unwritten_four_state_bits() {
    let d = load(
        "module test(input logic [3:0] data); logic [7:0] q; always_comb q[3:0] = data; endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[("data", true, 3, 0, 0), ("q", false, 5, 0x80, 0x40)],
        &[("q", 3, 0x80, 0x40)],
    );
}
