use vigil::ffi::CompileRequest;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::TransitionSystem;
use vigil::vir::{BitVector, BitWidth, Design, VirType};

fn load(source: &str) -> Design {
    try_load(source).unwrap()
}

fn try_load(source: &str) -> Result<Design, vigil::frontend::FrontendError> {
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
    .map(|lowered| lowered.design)
}

fn value(s: &TransitionSystem, d: &Design, name: &str, after: bool) -> Logic {
    let matches = |id| {
        let sig = d.signal(id);
        match name.rsplit_once('.') {
            Some((scope, leaf)) => d.scope(sig.scope).name == scope && sig.name == leaf,
            None => sig.name == name,
        }
    };
    let (id, v) = if let Some(i) = s.inputs.iter().find(|i| matches(i.signal)) {
        (i.signal, if after { &i.sampled } else { &i.before })
    } else {
        let u = s.updates.iter().find(|u| matches(u.signal)).unwrap();
        (u.signal, if after { &u.after } else { &u.before })
    };
    let ty = &d.signal(id).ty;
    let mut leaf = ty;
    let mut count = 1;
    while let VirType::FixedArray { element, range } = leaf {
        count *= range.left.abs_diff(range.right) + 1;
        leaf = element;
    }
    if ty == leaf {
        return v.clone();
    }
    let mut f = s.formula.clone();
    (0..count)
        .map(|i| v.array_leaf(&mut f, ty, i).unwrap())
        .collect::<Vec<_>>()
        .into_iter()
        .reduce(|a, b| f.logic_concat(a, b))
        .unwrap()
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
fn caliptra_microcode_rom_update_fits_a_solver_query() {
    let case = vigil::case::Case::read(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("benchmark/Liveness/cases/LIV-000437/vigil.toml"),
    )
    .unwrap();
    let targets = ["counter_keygen_a_liveness_a".to_owned()];
    let d = vigil::frontend::Lowering::for_targets(&targets)
        .design(&case.request)
        .unwrap()
        .design;
    let s = TransitionSystem::with_options(&d, &[], case.transition_options()).unwrap();
    Query::new(&[s.relation], &[]).unwrap();
}

#[test]
fn priority_case_nbas_select_a_value_without_overwriting_disabled_lanes() {
    let d = load(
        r#"module test(input logic clk, en, use_a, use_b, tail,
            input logic [1:0] addr, input logic [3:0] seed);
        logic [3:0] q, flat;
        always @(posedge clk) begin
            q <= seed;
            if (en) casez (addr)
                2'b0?: if (use_a) q[2:1] <= 2'bxz;
                2'b?1: if (use_b) q[2:1] <= 2'b01;
                default:          q[2:1] <= 2'b10;
            endcase
            if (tail) q[1] <= 1'b0;
        end
        // Reference uses blocking updates and explicit four-state matches.
        always @(posedge clk) begin
            automatic logic [3:0] next_word;
            next_word = seed;
            if (en) begin
                if (addr[1] === 1'b0 || addr[1] === 1'bz) begin
                    if (use_a) next_word[2:1] = 2'bxz;
                end else if (addr[0] === 1'b1 || addr[0] === 1'bz) begin
                    if (use_b) next_word[2:1] = 2'b01;
                end else next_word[2:1] = 2'b10;
            end
            if (tail) next_word[1] = 1'b0;
            flat <= next_word;
        end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn comb_output_slices_preserve_local_guards_and_ignore_sibling_feedback() {
    let d = load(
        r#"module test(input logic clk, en, input logic [1:0] sel, data);
        logic [1:0] offset, ns;
        wire arc = offset == 2;
        logic [3:0] q, flat;
        always_comb begin
            automatic logic take;
            take = en;
            offset = 0;
            ns = 1;
            casez (sel)
                2'b0?: begin
                    if (arc) ns = 3;
                    if (take) offset = data;
                end
                2'b?1: offset = 1;
                default: ;
            endcase
        end
        logic [1:0] ref_offset, ref_ns;
        always_comb begin
            ref_ns = 1;
            casez (sel)
                2'b0?: begin
                    ref_offset = 0;
                    if (en) ref_offset = data;
                    if (ref_offset == 2) ref_ns = 3;
                end
                2'b?1: ref_offset = 1;
                default: ref_offset = 0;
            endcase
        end
        always @(posedge clk) begin q <= {offset,ns}; flat <= {ref_offset,ref_ns}; end
        endmodule"#,
    );
    check_layout(d, &[]);
    let d = load(
        r#"module test(input logic a);
        logic x, sibling;
        wire arc = ~x;
        always_comb begin
            automatic logic guard_value = arc;
            sibling = a;
            x = 0;
            if (guard_value) x = 1;
        end
        endmodule"#,
    );
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(
        err.contains("cycle") || err.contains("incomplete combinational read"),
        "{err}"
    );
}

#[test]
fn comb_output_slices_keep_pure_call_inputs() {
    let d = load(
        r#"module test(input logic clk, en, d);
        function automatic logic inv(input logic x); return ~x; endfunction
        logic a, b;
        wire arc = ~a;
        always_comb begin
            automatic logic guard_value = inv(en);
            b = inv(arc);
            a = 0;
            if (inv(guard_value)) a = inv(d);
        end
        logic ref_a;
        always_comb begin ref_a = 0; if (en) ref_a = ~d; end
        logic [1:0] q, flat;
        always @(posedge clk) begin q <= {a,b}; flat <= {ref_a, ~(~ref_a)}; end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn comb_output_slices_reject_feedback_through_pure_calls() {
    let d = load(
        r#"module test(input logic d);
        function automatic logic inv(input logic x); return ~x; endfunction
        logic a, b;
        wire arc = ~a;
        always_comb begin b = d; a = inv(arc); end
        endmodule"#,
    );
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(
        err.contains("combinational cycle/read-before-write"),
        "{err}"
    );
}

#[test]
fn comb_output_slices_do_not_drop_stateful_calls_with_dead_results() {
    let d = load(
        r#"module test(input logic d);
        function automatic logic remember(input logic en);
            static logic last;
            if (en) last = 1;
            return last;
        endfunction
        logic a, b;
        always_comb begin b = remember(d); b = 0; a = d; end
        endmodule"#,
    );
    // Overwriting the return value must not hide the static storage write.
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(
        err.contains("stateful combinational function call requires event scheduling"),
        "{err}"
    );
}

#[test]
fn comb_output_slices_keep_only_related_case_loops() {
    let d = load(
        r#"module test(input logic clk, mode, en, seed, input logic [2:0] data);
        logic a, b;
        logic [2:0] word1;
        wire done = ~a;
        always_comb begin
            a = en;
            b = seed;
            word1 = data;
            case (mode)
                1'b0: begin a = data[0]; b |= done; end
                1'b1: for (int i=1; i<3; i++) begin
                    automatic logic lane = data[i] ^ done;
                    word1[i] = lane;
                end
                default: ;
            endcase
        end
        logic [4:0] q, flat;
        always @(posedge clk) begin
            q <= {a,b,word1};
            case (mode)
                1'b0: flat <= {data[0], seed | ~data[0], data};
                1'b1: flat <= {en, seed, data[2:1] ^ {2{~en}}, data[0]};
                default: flat <= {en, seed, data};
            endcase
        end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn comb_output_slices_track_loop_header_writes_even_with_an_empty_body() {
    let d = load(
        r#"module test(input logic clk, seed, tail);
        logic a, b;
        wire arc = ~a;
        always_comb begin
            automatic int i, limit;
            limit = 1;
            for (i=0, b=arc; i<limit; i++, b |= tail) ;
            a = seed;
            for (int j=0; j<0; j++) a = tail;
        end
        logic [1:0] q, flat;
        always @(posedge clk) begin q <= {a,b}; flat <= {seed, ~seed | tail}; end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn comb_output_slices_reject_feedback_through_a_loop() {
    let d = load(
        r#"module test(input logic d);
        logic a, b;
        wire arc = ~a;
        always_comb begin
            b = d;
            a = 0;
            for (int i=0; i<2; i++) a |= arc;
        end
        endmodule"#,
    );
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(
        err.contains("combinational cycle/read-before-write"),
        "{err}"
    );
}

#[test]
fn comb_output_slices_do_not_skip_assumptions_in_dead_loops() {
    let d = load(
        r#"module test(input logic d);
        logic a, b;
        always_comb begin
            for (int i=0; i<1; i++) assume (d);
            a = d;
            b = ~d;
        end
        endmodule"#,
    );
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(
        err.contains("ImmediateAssertion") && err.contains("Assume"),
        "{err}"
    );
}

#[test]
fn packed_prefix_loop_reads_only_the_previously_written_lane() {
    let d = load(
        r#"module test(input logic clk, input logic [7:0] a);
        logic [7:0] prefix, q, flat;
        always_comb begin
            prefix[0] = a[0];
            for (int i=1; i<8; i++) prefix[i] = prefix[i-1] | a[i];
        end
        always @(posedge clk) begin
            q <= prefix;
            flat <= {|a, |a[6:0], |a[5:0], |a[4:0], |a[3:0], |a[2:0], |a[1:0], a[0]};
        end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn selected_driver_reads_use_final_lanes_and_local_reads_use_blocking_order() {
    let d = load(
        r#"module test(input logic clk, sel, input logic [3:0] a);
        typedef struct packed { logic [0:3] addr; logic fault; } req_t;
        req_t req;
        wire match_addr = ^req.addr[1+:2];
        logic [4:0] q, flat;
        wire [3:0] addr_ref = {a[3:1], 1'b1};
        always_comb begin
            req.addr = a;
            if (sel) req.fault = 1'b0;
            req.addr[3] |= 1'b1;
            if (sel) req.addr[1] = ~req.addr[1];
            req.fault = match_addr;
        end
        always @(posedge clk) begin
            q <= req;
            if (sel) flat <= {addr_ref[3],~addr_ref[2],addr_ref[1:0], ^{~addr_ref[2],addr_ref[1]}};
            else flat <= {addr_ref, ^addr_ref[2:1]};
        end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn sibling_owned_field_is_readable_but_overlapping_feedback_is_rejected() {
    let d = load(
        r#"module test(input logic clk, input logic a);
        logic [1:0] word1, observed, q, flat;
        assign word1[1] = a;
        always_comb begin word1[0] = !word1[1]; observed = word1; end
        always @(posedge clk) begin q <= observed; flat <= {a,!a}; end
        endmodule"#,
    );
    check_layout(d, &[]);
    let d = load(
        r#"module test(input logic a);
        typedef struct packed { logic addr, fault; } req_t;
        req_t req;
        wire match_addr = req.addr;
        always_comb begin
            req.addr = a;
            req.fault = match_addr;
            req.addr = !req.fault;
        end
        endmodule"#,
    );
    let err = TransitionSystem::with_expressions(&d, &[])
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("cycle") || err.contains("incomplete combinational read"),
        "{err}"
    );
}

#[test]
fn indexed_and_default_packed_array_patterns_follow_the_declared_direction() {
    let d = load(
        r#"module test(input logic clk, input logic [1:0] d);
        logic [1:3][1:0] q;
        logic [5:0] flat;
        always @(posedge clk) begin
            q <= '{3: 2'b10, 1: d, default: 2'bxz};
            flat <= {d, 2'bxz, 2'b10};
        end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn fixed_array_copies_follow_declaration_order_across_ports_and_writes() {
    check_layout(
        load(
            r#"
        module peer(input logic [1:0] b[2:0], output logic [1:0] c[-1:1]);
            assign c = b;
        endmodule
        module test(input logic clk, input logic [1:0] a[0:2]);
            logic [1:0] c[-1:1], saved[2:0];
            peer u(a,c);
            logic [5:0] saved_ref;
            logic [11:0] q, flat;
            always @(posedge clk) begin
                automatic logic [1:0] tmp[0:2];
                tmp = c;
                saved <= tmp;
                q <= {u.b[2],u.b[1],u.b[0],c[-1],c[0],c[1]};
                flat <= {2{a[0],a[1],a[2]}};
                saved_ref <= {a[0],a[1],a[2]};
            end
        endmodule"#,
        ),
        &[("saved", "saved_ref")],
    );
}

#[test]
fn fixed_array_copies_preserve_equivalent_packed_elements() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [1:0][3:0] a[0:1]);
            typedef struct packed {logic [3:0] hi, lo;} pair_t;
            logic [7:0] b[1:0]; pair_t c[0:1];
            assign b = a;
            assign c = b;
            logic [15:0] q, flat;
            always @(posedge clk) begin
                q <= {c[0].hi,c[0].lo,c[1].hi,c[1].lo};
                flat <= {a[0],a[1]};
            end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn fixed_array_nested_copy_preserves_converted_two_state_lanes() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic a[0:1][1:0]);
            bit b[0:1][1:0], c[1:0][-1:0];
            // Conversion belongs to the individual elements, not the whole-array copy.
            assign b = '{'{a[0][1], a[0][0]}, '{a[1][1], a[1][0]}};
            assign c = b;
            logic [3:0] q, flat;
            always @(posedge clk) begin
                q <= {c[1][-1],c[1][0],c[0][-1],c[0][0]};
                flat <= {a[0][1] === 1'b1, a[0][0] === 1'b1,
                         a[1][1] === 1'b1, a[1][0] === 1'b1};
            end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn incompatible_storage_copies_fail_closed_even_after_lowering() {
    use vigil::vir::ExprKind;
    for (dest, actual) in [
        ("logic [7:0] dst_t", "logic [3:0] src_t[2]"),
        ("logic [3:0] dst_t[2]", "logic [7:0] src_t"),
        ("logic [7:0] dst_t[2]", "logic [7:0] src_t[3]"),
        ("logic [7:0] dst_t[2]", "logic [3:0] src_t[2]"),
        ("logic [7:0] dst_t[2]", "logic signed [7:0] src_t[2]"),
        ("bit [7:0] dst_t[2]", "logic [7:0] src_t[2]"),
        ("logic [7:0] dst_t[2][3]", "logic [7:0] src_t[3][2]"),
        ("struct {logic x;} dst_t", "struct {logic y;} src_t"),
    ] {
        let source = format!(
            "module test; typedef {dest}; typedef {actual}; dst_t ok, q; src_t bad; assign q = ok; endmodule"
        );
        assert!(
            try_load(&source.replace("= ok", "= bad")).is_err(),
            "{dest} <- {actual}"
        );
        // Redirect the valid signal reference to bypass Slang's assignment check.
        let mut d = load(&source);
        let ok = d.signals().iter().find(|s| s.name == "ok").unwrap().id;
        let bad = d
            .signals()
            .iter()
            .find(|s| s.name == "bad")
            .unwrap()
            .clone();
        let rhs = d
            .expressions
            .iter_mut()
            .find(|e| e.kind == ExprKind::Signal(ok))
            .unwrap();
        rhs.kind = ExprKind::Signal(bad.id);
        rhs.ty = bad.ty;
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(
            err.contains("incompatible unpacked storage assignment"),
            "{err}"
        );
    }
}

#[test]
fn fixed_array_patterns_match_each_declared_lane() {
    for (left, mid, right) in [(2, 1, 0), (0, 1, 2), (-1, 0, 1)] {
        for ty in ["logic", "bit"] {
            let [k0, k1, k2] = [left, mid, right].map(|i| if i == 0 { "x" } else { "y" });
            check_layout(
                load(&format!(
                    "module test(input logic clk, a, b, c);
                    typedef {ty} lane_t;
                    wire x = lane_t'(a), y = lane_t'(b), z = lane_t'(c);
                    lane_t pos[{left}:{right}], keyed[{left}:{right}], zeros[{left}:{right}];
                    assign pos = '{{a,b,c}};
                    assign keyed = '{{0:a, default:b}};
                    assign zeros = '{{default:'0}};
                    logic [8:0] q, flat;
                    always @(posedge clk) begin
                        q <= {{pos[{left}],pos[{mid}],pos[{right}],
                               keyed[{left}],keyed[{mid}],keyed[{right}],
                               zeros[{left}],zeros[{mid}],zeros[{right}]}};
                        flat <= {{x,y,z,{k0},{k1},{k2},3'b000}};
                    end endmodule"
                )),
                &[],
            );
        }
    }
}

#[test]
fn fixed_array_patterns_nest_and_project_only_the_requested_bits() {
    check_layout(
        load(
            r#"module test(input logic clk, d);
            typedef struct {bit tag; logic data;} entry_t;
            entry_t records[2];
            logic [1:0] m[2][3];
            assign records = '{default:entry_t'{tag:d, data:1'bz}};
            assign m = '{'{default:{records[1].tag, records[0].data}},
                         '{m[0][2], 2'bxz, {m[1][0][0], d}}};
            logic [7:0] q, flat;
            always @(posedge clk) begin
                q <= {m[0][1],m[1][0],m[1][1],m[1][2]};
                flat <= {bit'(d),1'bz,bit'(d),1'bz,2'bxz,1'bz,d};
            end endmodule"#,
        ),
        &[],
    );
}

#[test]
fn fixed_array_pattern_initializers_and_parameter_constants() {
    let d = load(
        r#"module test;
        localparam logic [3:0] Masks [4:6] = '{4'h1,4'h2,4'hf};
        typedef struct packed {bit tag; logic data;} entry_t;
        entry_t entries[0:1] = '{default:'0};
        logic [7:0] zeros [2][3] = '{default:'{default:'0}};
        logic [3:0] m [2][4:6];
        initial m = '{Masks, '{default:4'ha}};
        endmodule"#,
    );
    assert!(
        d.expressions
            .iter()
            .any(|e| matches!(e.kind, vigil::vir::ExprKind::ArrayConstant(_)))
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    let mut correct = s.formula.boolean(true);
    for (name, bits) in [("entries", 0), ("zeros", 0), ("m", 0x12faaa)] {
        let v = value(&s, &d, name, false);
        let expected = s.formula.logic_known(v.width(), bits, false);
        let eq = s.formula.same_value(v, expected);
        correct = s.formula.and(correct, eq);
    }
    let wrong = s.formula.not(correct);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for (query, status) in [
        (vec![initial.clone()], Status::Sat),
        (vec![initial, wrong], Status::Unsat),
    ] {
        assert_eq!(
            solver
                .check(&Query::new(&query, &[]).unwrap())
                .unwrap()
                .status,
            status
        );
    }
}

#[test]
fn fixed_array_pattern_boundaries_fail_closed() {
    for (body, diagnostic) in [
        ("logic b,c,arr[2]; initial '{b,c} = arr;", "rvalue"),
        ("logic arr[]; initial arr = '{a,a};", "DynamicArrayType"),
        ("logic arr[$]; initial arr = '{a,a};", "QueueType"),
        (
            "logic arr[int]; initial arr = '{0:a};",
            "AssociativeArrayType",
        ),
    ] {
        let source = format!("module test(input logic a); {body} endmodule");
        let err = try_load(&source).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{body}: {err}");
    }
    for pattern in ["'{default:i++}", "'{i++,i}", "'{2{i++}}"] {
        let d = load(&format!(
            "module test(input logic clk); int arr[2]; always @(posedge clk) begin
             automatic int i = 0; arr = {pattern}; end endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains("side effects"), "{pattern}: {err}");
    }
    let d = load("module test; int arr[2]; initial arr = '{default:$urandom}; endmodule");
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(err.contains("side effects"), "{err}");

    let d = load(
        "module test(input logic clk, d); typedef logic arr_t[2]; typedef logic [1:0] word_t;
         word_t q; always @(posedge clk) q <= word_t'(arr_t'{d,d}); endmodule",
    );
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(err.contains("bitstream conversion"), "{err}");
}

#[test]
fn packed_struct_behaves_like_its_explicit_bit_layout_on_every_clock_edge() {
    let d = load(
        r#"
        typedef struct packed { bit [1:0] tag; logic signed [0:2] delta; } payload_t;
        typedef struct packed { logic head; payload_t payload; logic [1:0] tail; } word_t;
        module test(input logic clk, en, input logic [7:0] data, input logic [1:0] ix);
            word_t q, wired_word, pattern_word;
            logic [7:0] flat, seen, seen_ref, assembled, assembled_ref, pattern, pattern_ref;
            logic [1:0] typed_tag, typed_ref, raw_tag, raw_ref;
            typedef bit [1:0] tag_t;
            // The order of these drivers and named setters is not the bit order.
            assign wired_word.tail = data[1:0];
            assign wired_word.payload.delta = data[4:2];
            assign wired_word.head = data[7];
            assign wired_word.payload.tag = data[6:5];
            assign pattern_word = '{payload:'{delta:data[4:2], tag:data[6:5]},
                                    head:data[7], default:'0};
            always @(posedge clk) begin
                q <= data;
                flat <= data;
                if (en) begin
                    q.payload.delta[ix] <= data[0];
                    if (ix < 3) flat[4-ix] <= data[0];
                end
                seen <= q.payload.delta;
                seen_ref <= {{5{flat[4]}},flat[4:2]};
                typed_tag <= q.payload.tag;
                typed_ref <= tag_t'(flat[6:5]);
                raw_tag <= q[6:5];
                raw_ref <= flat[6:5];
                assembled <= wired_word;
                assembled_ref <= {data[7],tag_t'(data[6:5]),data[4:0]};
                pattern <= pattern_word;
                pattern_ref <= {data[7],tag_t'(data[6:5]),data[4:2],2'b00};
            end
        endmodule"#,
    );
    check_layout(
        d,
        &[
            ("seen", "seen_ref"),
            ("typed_tag", "typed_ref"),
            ("raw_tag", "raw_ref"),
            ("assembled", "assembled_ref"),
            ("pattern", "pattern_ref"),
        ],
    );
}

#[test]
fn hard_packed_union_members_alias_one_word_even_for_partial_four_state_writes() {
    let d = load(
        r#"
        typedef struct packed { logic [3:0] hi, lo; } halves_t;
        typedef union packed signed {
            logic [7:0] raw;
            halves_t parts;
            bit [7:0] clean;
            logic [0:7] ascending;
        } word_t;
        module test(input logic clk, en, input logic [2:0] ix, input logic [7:0] data);
            typedef bit [7:0] byte2_t;
            typedef bit [1:0] pair2_t;
            word_t q, wired_word;
            logic [7:0] flat, observed, expected, wired, wired_ref;
            logic [9:0] wide, wide_ref;
            assign wired_word.parts.lo = data[3:0];
            assign wired_word.raw[7:4] = data[7:4];
            always @(posedge clk) begin
                observed <= q.clean;
                expected <= byte2_t'(flat);
                wide <= q;
                wide_ref <= {{2{flat[7]}}, flat};
                wired <= wired_word.raw;
                wired_ref <= data;
                q.raw <= data;
                flat <= data;
                q.parts.hi <= data[3:0];
                flat[7:4] <= data[3:0];
                q.clean[3:2] <= data[7:6];
                flat[3:2] <= pair2_t'(data[7:6]);
                if (en) begin
                    q.ascending[ix] <= data[0];
                    flat[7-ix] <= data[0];
                end
            end
        endmodule"#,
    );
    check_layout(
        d,
        &[
            ("observed", "expected"),
            ("wide", "wide_ref"),
            ("wired", "wired_ref"),
        ],
    );
}

fn check_layout(d: Design, observations: &[(&str, &str)]) {
    let mut s = TransitionSystem::with_options(
        &d,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let mut enabled = vec![s.relation.clone()];
    for (after, level) in [(false, 0), (true, 1)] {
        let clk = value(&s, &d, "clk", after);
        let level = s.formula.logic_known(1, level, false);
        enabled.push(s.formula.same_value(clk, level));
    }
    let q = value(&s, &d, "q", false);
    let flat = value(&s, &d, "flat", false);
    enabled.push(s.formula.same_value(q, flat));
    let mut agrees = s.formula.boolean(true);
    for (name, reference) in std::iter::once(("q", "flat")).chain(observations.iter().copied()) {
        let a = value(&s, &d, name, true);
        let b = value(&s, &d, reference, true);
        let equal = s.formula.same_value(a, b);
        agrees = s.formula.and(agrees, equal);
    }
    let mut violation = enabled.clone();
    violation.push(s.formula.not(agrees));
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        for (query, expected) in [(&enabled, Status::Sat), (&violation, Status::Unsat)] {
            assert_eq!(
                solver
                    .check(&Query::new(query, &[]).unwrap())
                    .unwrap()
                    .status,
                expected,
                "{backend:?}"
            );
        }
    }
}

#[test]
fn typed_member_read_modify_write_and_concat_cast_each_destination() {
    let d = load(
        r#"module test(input logic clk);
            typedef struct packed { bit [1:0] tag; logic [1:0] data; } word_t;
            word_t q;
            logic [3:0] incremented, assembled;
            always @(posedge clk) begin
                q = 4'bxz00;
                q.tag++;
                incremented <= q;
                {q.tag, q.data} = 4'bzxzx;
                assembled <= q;
            end
        endmodule"#,
    );
    let mut s = TransitionSystem::with_expressions(&d, &[]).unwrap();
    row(
        &mut s,
        &d,
        &[("clk", false, 0, 0, 0), ("clk", true, 1, 0, 0)],
        &[("incremented", 4, 0, 0), ("assembled", 0, 1, 2)],
    );
}

#[test]
fn continuous_concat_splits_the_sized_sum_and_converts_only_the_selected_lanes() {
    let d = load(
        r#"module test(input bit clk, input logic [3:0] a,b, input logic [5:0] data);
        wire carry;
        wire [3:0] sum;
        assign {carry, sum} = a + b;
        wire [0:3] scattered;
        bit [1:0] two;
        assign {scattered[2:3], {two, scattered[0:1]}} = data;
        logic [4:0] result;
        logic [7:0] sample;
        always_ff @(posedge clk) begin
            result <= {carry, sum};
            sample <= {scattered, two, scattered[1:2]};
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
    // data = z1_xz_1x -> scattered = 1xz1, two = 00; partial read = xz.
    for (a, b, expected) in [(15, 1, 16), (3, 4, 7)] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("a", true, a, 0, 0),
                ("b", true, b, 0, 0),
                ("data", true, 0b010010, 0b001001, 0b100100),
            ],
            &[("result", expected, 0, 0), ("sample", 0x90, 0x42, 0x21)],
        );
    }
}

#[test]
fn static_block_locals_retain_only_unwritten_values_between_edges() {
    let d = load(
        "module test(input bit clk,en, input logic [3:0] data, output logic [3:0] q, seen);
        always @(posedge clk) begin : accum
            static logic [3:0] n = 3;
            logic [3:0] tmp;
            tmp = data;
            if (en) n <= n + tmp;
            q <= n;
        end
        always @* seen = accum.n;
        endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let n = value(&s, &d, "accum.n", false);
    let three = s.formula.logic_known(4, 3, false);
    let initial = s.formula.same_value(n, three);
    let bad = s.formula.not(initial);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for (query, expected) in [
        (vec![s.declaration_initial.clone()], Status::Sat),
        (vec![s.declaration_initial.clone(), bad], Status::Unsat),
    ] {
        assert_eq!(
            solver
                .check(&Query::new(&query, &[]).unwrap())
                .unwrap()
                .status,
            expected
        );
    }
    for (clock, en, answer) in [(0, 1, 9), (0, 0, 7), (1, 1, 7)] {
        let observed: &[(&str, u64, u64, u64)] = if clock == 0 {
            &[
                ("accum.n", answer, 0, 0),
                ("q", 7, 0, 0),
                ("seen", answer, 0, 0),
            ]
        } else {
            &[("accum.n", 7, 0, 0), ("seen", 7, 0, 0)]
        };
        row(
            &mut s,
            &d,
            &[
                ("clk", false, clock, 0, 0),
                ("clk", true, 1 - clock, 0, 0),
                ("en", true, en, 0, 0),
                ("data", true, 2, 0, 0),
                ("accum.n", false, 7, 0, 0),
                ("seen", false, 7, 0, 0),
            ],
            observed,
        );
    }
}

#[test]
fn static_function_calls_share_only_selected_updates_and_initialize_once() {
    let d = load(
        "module test(input bit clk,en, output logic [7:0] a,b);
        function static logic [7:0] next_id();
            static logic [7:0] n = 10;
            n = n + 1;
            return n;
        endfunction
        function static logic [7:0] wrap(); return next_id(); endfunction
        always @(posedge clk) begin
            if(en) a <= wrap();
            b <= next_id();
        end
        endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let n = value(&s, &d, "n", false);
    let ten = s.formula.logic_known(8, 10, false);
    let ok = s.formula.same_value(n, ten);
    let bad = s.formula.not(ok);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for (mut assertions, status) in [(vec![], Status::Sat), (vec![bad], Status::Unsat)] {
        assertions.push(s.declaration_initial.clone());
        assert_eq!(
            solver
                .check(&Query::new(&assertions, &[]).unwrap())
                .unwrap()
                .status,
            status
        );
    }
    for (pre, en, a, b) in [(10, 1, 11, 12), (12, 0, 7, 13), (13, 1, 14, 15)] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("en", true, en, 0, 0),
                ("n", false, pre, 0, 0),
                ("a", false, 7, 0, 0),
            ],
            &[("a", a, 0, 0), ("b", b, 0, 0), ("n", b, 0, 0)],
        );
    }
}

#[test]
fn static_function_scratch_is_combinational_but_stateful_calls_are_not_pure() {
    let d = load(
        "module test(input bit clk,input logic [3:0] d,output logic [3:0] q);
        function logic [3:0] f(input logic [3:0] x);
            logic [3:0] t; t = x + 1; return t;
        endfunction
        wire [3:0] v = f(d); always @(posedge clk) q <= v;
        endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    assert!(s.updates.iter().all(|u| d.signal(u.signal).name != "t"));
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("d", true, 6, 0, 0),
        ],
        &[("q", 7, 0, 0)],
    );
    for (body, expected) in [
        ("assign a=f();", "side effects"),
        ("always @(posedge clk) a<=f()+f();", "order-dependent"),
        (
            "always @(posedge clk) a<=f(); always @(negedge clk) b<=f();",
            "multiple procedural writers",
        ),
    ] {
        let d = load(&format!(
            "module test(input bit clk, output logic [7:0] a,b);
           function logic [7:0] f(); static logic [7:0] n; n++; return n; endfunction
           {body} endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn unrolled_static_lanes_match_a_flat_four_state_reference_across_callers() {
    let d = load(
        "module test(input bit clk, input logic [3:0] a,b, output logic [3:0] q,flat,v,w);
        function logic [3:0] ripple(input logic [3:0] x);
            logic [3:0] t;
            for (int j=0; j<4; j++) begin
                if (j==0) t[j]=x[j]; else t[j]=t[j-1]^x[j];
            end
            return t;
        endfunction
        always @(posedge clk) q <= ripple(a);
        always @(posedge clk) v <= ripple(b);
        always @(posedge clk) begin
            flat <= {^a,^a[2:0],^a[1:0],a[0]};
            w <= {^b,^b[2:0],^b[1:0],b[0]};
        end endmodule",
    );
    check_layout(d, &[("v", "w")]);
}

#[test]
fn loop_keeps_a_static_lane_when_a_path_observes_its_old_value() {
    let d = load(
        "module test(input bit clk, en, input logic [3:0] x, output logic [3:0] q);
        function logic [3:0] f(input logic [3:0] a, input bit write_last);
            logic [3:0] t;
            for(int j=0;j<4;j++) if(j!=3 || write_last) t[j]=a[j];
            return t;
        endfunction
        always @(posedge clk) q <= f(x,en);
        endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    for (en, expected) in [(0, 10), (1, 2)] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("t", false, 8, 0, 0),
                ("x", true, 2, 0, 0),
                ("en", true, en, 0, 0),
            ],
            &[("q", expected, 0, 0), ("t", expected, 0, 0)],
        );
    }
}

#[test]
fn static_function_slots_are_per_instance_and_return_branches_merge_their_writes() {
    let d = load(
        "module counter(input bit clk, add, output bit [7:0] q);
        function automatic bit [7:0] f(input bit inc);
            static bit [7:0] n = 10;
            if (inc) begin n += 2; return n; end
            else begin n -= 3; return n; end
        endfunction
        always @(posedge clk) q <= f(add);
        endmodule
        module test(input bit clk);
            bit [7:0] a,b;
            counter u(clk,1'b1,a), v(clk,1'b0,b);
        endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let pre = s.declaration_initial.clone();
    let clk = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "clk")
        .unwrap()
        .clone();
    let lo = s.formula.logic_known(1, 0, false);
    let hi = s.formula.logic_known(1, 1, false);
    let rise0 = s.formula.same_value(clk.before, lo);
    let rise1 = s.formula.same_value(clk.sampled, hi);
    let mut correct = s.formula.boolean(true);
    let mut checked = 0;
    for u in &s.updates {
        let signal = d.signal(u.signal);
        if signal.name != "n" && signal.name != "q" {
            continue;
        }
        let scope = std::iter::successors(Some(signal.scope), |s| d.scope(*s).parent)
            .find(|s| d.scope(*s).kind == vigil::vir::ScopeKind::ModuleInstance)
            .unwrap();
        let expected = match d.scope(scope).name.as_str() {
            "u" => 12,
            "v" => 7,
            _ => panic!("unexpected instance"),
        };
        let word = s.formula.logic_known(8, expected, false);
        let eq = s.formula.same_value(u.after.clone(), word);
        correct = s.formula.and(correct, eq);
        checked += 1;
    }
    assert_eq!(checked, 4);
    let inputs = [s.relation.clone(), pre, rise0, rise1];
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let mut bad = inputs.to_vec();
    bad.push(s.formula.not(correct));
    for (assertions, status) in [(&inputs[..], Status::Sat), (&bad, Status::Unsat)] {
        assert_eq!(
            solver
                .check(&Query::new(assertions, &[]).unwrap())
                .unwrap()
                .status,
            status
        );
    }
}

#[test]
fn continuous_concat_cannot_mask_an_overlapping_driver() {
    for assignments in [
        "assign {a[2:1],b} = d; assign a[2] = d[0];",
        "assign {a[2],a[2],b} = d;",
    ] {
        let d = load(&format!(
            "module test(input logic [2:0] d); wire [3:0] a; wire b; {assignments} endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains("overlapping"), "{assignments}: {err}");
    }
}

#[test]
fn gaps_between_continuous_net_drives_read_as_z_in_declared_order() {
    let d = load(
        "module test(input logic clk); wire [0:1][0:3] w; logic [7:0] seen;
         assign w[1][1 +: 2] = 2'b01; assign w[0] = 4'b10xz;
         always @(posedge clk) seen <= w; endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[("clk", false, 0, 0, 0), ("clk", true, 1, 0, 0)],
        &[("seen", 0x82, 0x20, 0x19)],
    );
}

#[test]
fn bedrock_delay_samples_an_entire_packed_element_and_a_single_valid_bit() {
    let upstream = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/bedrock-rtl/upstream"
    );
    let d = vigil::frontend::lower(&CompileRequest {
        source_files: vec![format!("{upstream}/delay/rtl/br_delay_valid.sv")],
        top_modules: vec!["br_delay_valid".into()],
        include_dirs: vec![format!("{upstream}/macros")],
        parameters: vec!["NumStages=2".into(), "Width=8".into()],
        defines: vec![],
        allow_hierarchical_const: false,
    })
    .unwrap()
    .design;
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("rst", true, 0, 0, 0),
            ("in_valid", false, 1, 0, 0),
            ("in_valid", true, 1, 0, 0),
            ("in", false, 0x56, 0, 0),
            ("in", true, 0x56, 0, 0),
            ("stage_valid", false, 3, 0, 0),
            ("stage", false, 0x123456, 0, 0),
        ],
        &[("stage_valid", 7, 0, 0), ("stage", 0x345656, 0, 0)],
    );
}

#[test]
fn continuous_lane_follows_input_while_neighboring_lanes_shift_only_on_posedge() {
    let d = load(
        "module test(input logic clk, in_valid); logic [2:0] stage_valid;
         assign stage_valid[0] = in_valid;
         always_ff @(posedge clk) stage_valid[2:1] <= stage_valid[1:0]; endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    for (clk, next_clk, pre, old_input, new_input, post) in
        [(0, 0, 2, 0, 1, 3), (0, 1, 3, 1, 1, 7), (1, 0, 6, 0, 0, 6)]
    {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, clk, 0, 0),
                ("clk", true, next_clk, 0, 0),
                ("stage_valid", false, pre, 0, 0),
                ("in_valid", false, old_input, 0, 0),
                ("in_valid", true, new_input, 0, 0),
            ],
            &[("stage_valid", post, 0, 0)],
        );
    }
    let pre = value(&s, &d, "stage_valid", false);
    let bit = s.formula.logic_extract(pre.clone(), 0, 0);
    let input = value(&s, &d, "in_valid", false);
    let equal = s.formula.same_value(bit, input);
    let wrong = s.formula.not(equal);
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    let upper = s.formula.logic_extract(pre, 2, 1);
    let unknown = s.formula.logic_x(2, false);
    let default = s.formula.same_value(upper, unknown);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for (assertions, expected) in [
        (vec![initial.clone()], Status::Sat),
        (vec![initial.clone(), wrong.clone()], Status::Unsat),
        (vec![initial, s.formula.not(default)], Status::Unsat),
        (vec![s.relation.clone(), wrong], Status::Unsat),
    ] {
        assert_eq!(
            solver
                .check(&Query::new(&assertions, &[]).unwrap())
                .unwrap()
                .status,
            expected
        );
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
fn unpacked_struct_preserves_field_types_across_copy_update_and_initialization() {
    let d = load(
        r#"
        typedef struct { bit [1:0] tag; logic [2:0] data; } item_t;
        typedef struct { logic flag; item_t item; } outer_t;
        module test(input logic clk, input outer_t incoming);
          outer_t q, copy;
          item_t pat;
          logic [2:0] seen;
          always @(posedge clk) begin
            q <= incoming;
            q.item.data[1] <= 1'bz;
            copy <= q;
            pat <= '{data:q.item.data, tag:q.item.data[1:0]};
            seen <= q.item.data;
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
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("incoming", true, 0b101001, 0b000100, 0),
            ("q", false, 0b010001, 0b000010, 0),
        ],
        &[
            ("q", 0b101001, 0b000100, 0b000010),
            ("copy", 0b010001, 0b000010, 0),
            ("pat", 0b01001, 0b00010, 0),
            ("seen", 1, 2, 0),
        ],
    );
    let q = value(&s, &d, "q", false);
    let zero = s.formula.bits(6, 0);
    // Only flag and data start out X. Both tag bits start known zero.
    let defaults = s.formula.bits(6, 0b100111);
    let specials = s.formula.eq(q.special(), defaults);
    let payload = s.formula.eq(q.payload(), zero);
    let correct = s.formula.and(specials, payload);
    let wrong = s.formula.not(correct);
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    let input = value(&s, &d, "incoming", true);
    let illegal = s.formula.bits(6, 0b010000);
    let illegal = s.formula.eq(input.special(), illegal);
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    for (assertions, status) in [
        (vec![initial.clone()], Status::Sat),
        (vec![initial, wrong], Status::Unsat),
        (vec![s.relation.clone(), illegal], Status::Unsat),
    ] {
        assert_eq!(
            solver
                .check(&Query::new(&assertions, &[]).unwrap())
                .unwrap()
                .status,
            status
        );
    }
}

#[test]
fn unpacked_struct_constants_and_invalid_array_indices_keep_member_defaults() {
    let d = load(
        r#"
        package p;
          typedef struct { logic [1:0] data; bit tag; } rec_t;
          localparam rec_t C = '{tag:1'b1, data:2'bz1};
        endpackage
        module test(input logic clk, input logic [1:0] idx);
          p::rec_t records[1:0], q;
          always @(posedge clk) begin records[1] <= p::C; q <= records[idx]; end
        endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    for (index, bits, x) in [(0, 5, 0), (2, 0, 6)] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("records", false, 5, 0, 0),
                ("idx", true, index, 0, 0),
            ],
            &[("q", bits, x, 0), ("records", 0b011101, 0, 0b100000)],
        );
    }
}

#[test]
fn unpacked_ram_samples_old_word_and_only_updates_the_addressed_element() {
    let d = load(
        r#"module test(input logic clk, input logic signed [3:0] addr);
      logic [3:0] mem [-1:1]; bit [3:0] two [1:-1]; logic [3:0] seen, seen_two;
      always @(posedge clk) begin
        seen <= mem[addr]; seen_two <= two[addr];
        mem[addr] <= 4'b1xz0; two[addr] <= 4'b1xz0;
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
    for (addr, x, z, old, invalid, next, xm, zm, two) in [
        (15, 0, 0, 1, 0, 0x823, 0x400, 0x200, 0x328),
        (0, 0, 0, 2, 0, 0x183, 0x040, 0x020, 0x381),
        (1, 0, 0, 3, 0, 0x128, 0x004, 0x002, 0x821),
        (2, 0, 0, 0, 15, 0x123, 0, 0, 0x321),
        (0, 1, 0, 0, 15, 0x123, 0, 0, 0x321),
        (0, 0, 1, 0, 15, 0x123, 0, 0, 0x321),
    ] {
        row(
            &mut s,
            &d,
            &[
                ("clk", false, 0, 0, 0),
                ("clk", true, 1, 0, 0),
                ("addr", true, addr, x, z),
                ("mem", false, 0x123, 0, 0),
                ("two", false, 0x321, 0, 0),
            ],
            &[
                ("mem", next, xm, zm),
                ("two", two, 0, 0),
                ("seen", old, invalid, 0),
                ("seen_two", old, 0, 0),
            ],
        );
    }
}

#[test]
fn implicit_initial_decoders_follow_storage_without_initializing_a_latched_sibling() {
    use vigil::symbolic::transition::{InitialOptions, Uninitialized};
    let d = load(
        r#"module test(input logic clk, rst_n, enable);
            logic state, ready, held, busy;
            always_ff @(posedge clk) if (!rst_n) state <= 0;
            always @* begin
                ready = state === 1'b0;
                if (enable) held = state;
            end
            always @* busy = !ready;
        endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let solver = Portfolio::new(Config::new(env!("CARGO_BIN_EXE_vigil"))).unwrap();
    let state = value(&s, &d, "state", false);
    let ready = value(&s, &d, "ready", false);
    let busy = value(&s, &d, "busy", false);
    let held = value(&s, &d, "held", false);
    let enable = value(&s, &d, "enable", false);
    let zero = s.formula.logic_known(1, 0, false);
    let one = s.formula.logic_known(1, 1, false);
    let idle = s.formula.same_value(state, zero.clone());
    let expected_ready = s.formula.logic_ite(idle.clone(), one.clone(), zero.clone());
    let expected_busy = s.formula.logic_ite(idle.clone(), zero.clone(), one.clone());
    let r = s.formula.same_value(ready, expected_ready);
    let b = s.formula.same_value(busy, expected_busy);
    let both = s.formula.and(r, b);
    let mismatch = s.formula.not(both);
    for policy in [Uninitialized::LanguageDefault, Uninitialized::SymbolicBits] {
        let i = s
            .initial_state(
                &d,
                &InitialOptions {
                    uninitialized: policy,
                    ..Default::default()
                },
            )
            .unwrap()
            .predicate;
        let check = |terms: Vec<_>, expected| {
            assert_eq!(
                solver
                    .check(&Query::new(&terms, &[]).unwrap())
                    .unwrap()
                    .status,
                expected
            )
        };
        check(vec![i.clone()], Status::Sat);
        check(vec![i.clone(), mismatch.clone()], Status::Unsat);
        if policy == Uninitialized::SymbolicBits {
            let disabled = s.formula.same_value(enable.clone(), zero.clone());
            for bit in [&zero, &one] {
                let old = s.formula.same_value(held.clone(), bit.clone());
                check(
                    vec![i.clone(), disabled.clone(), idle.clone(), old],
                    Status::Sat,
                );
            }
            check(vec![i, s.formula.not(idle.clone())], Status::Sat);
        }
    }
}

#[test]
fn implicit_sensitivity_wakes_on_whole_signal_changes_and_otherwise_holds() {
    let d = load(
        r#"module test(input logic [1:0] addr, input logic enable);
        logic q = 1'b1;
        always @* if (enable) q = addr[0] === 1'b1;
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
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    s.relation = s.formula.and(s.relation.clone(), initial);
    for (old, new, en0, en1, expected) in [
        ((0, 0, 0), (0, 0, 0), 1, 1, 1), // No time-zero evaluation and no input event.
        ((0, 0, 0), (2, 0, 0), 1, 1, 0), // A change outside addr[0] still wakes @*.
        ((0, 2, 0), (0, 0, 2), 1, 1, 0), // X -> Z, even with the same known data bits.
        ((0, 0, 2), (0, 0, 2), 1, 1, 1),
        ((0, 0, 0), (0, 0, 0), 0, 1, 0), // OR, not AND, of the sensitivity changes.
        ((0, 0, 0), (2, 0, 0), 0, 0, 1), // Wakes, but the body does not write.
    ] {
        row(
            &mut s,
            &d,
            &[
                ("addr", false, old.0, old.1, old.2),
                ("addr", true, new.0, new.1, new.2),
                ("enable", false, en0, 0, 0),
                ("enable", true, en1, 0, 0),
            ],
            &[("q", expected, 0, 0)],
        );
    }
}

#[test]
fn implicit_lookup_settles_after_nba_without_changing_the_clocked_sample() {
    let d = load(
        r#"module lookup(input logic [1:0] addr, output logic y);
        always @* case (addr) 2: y=1; default: y=0; endcase
    endmodule
    module test(input logic clk);
        logic [1:0] addr; wire a,b; logic seen;
        lookup u(addr,a), v(2'd0,b);
        always_ff @(posedge clk) begin addr <= 2; seen <= a; end
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("test.addr", false, 0, 0, 0),
            ("u.y", false, 0, 0, 0),
            ("v.y", false, 0, 0, 0),
        ],
        &[
            ("test.addr", 2, 0, 0),
            ("seen", 0, 0, 0),
            ("u.y", 1, 0, 0),
            ("v.y", 0, 0, 0),
        ],
    );
}

#[test]
fn implicit_sha512_table_uses_its_new_address() {
    let table = include_str!(
        "../benchmark/Liveness/caliptra-ecc-v1.0/upstream/src/sha512/rtl/sha512_k_constants.v"
    );
    let d = load(&format!(
        "{table}\nmodule test(input wire [6:0] addr, output wire [63:0] k);
        sha512_k_constants rom(addr,k); endmodule"
    ));
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[("addr", false, 0, 0, 0), ("addr", true, 1, 0, 0)],
        &[("tmp_K", 0x7137449123ef65cd, 0, 0)],
    );
}

#[test]
fn implicit_chain_propagates_changes_but_not_spurious_wakes() {
    let d = load(
        "module test(input logic a, en); logic x,y,z; wire link = x;
        always @* z=y; always @* y=link; always @* x=a & en; endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    for (en, old_y, expected) in [(1, 0, 1), (0, 1, 1)] {
        row(
            &mut s,
            &d,
            &[
                ("a", false, 0, 0, 0),
                ("a", true, 1, 0, 0),
                ("en", false, en, 0, 0),
                ("en", true, en, 0, 0),
                ("x", false, 0, 0, 0),
                ("y", false, old_y, 0, 0),
                ("z", false, old_y, 0, 0),
            ],
            &[
                ("x", en, 0, 0),
                ("y", expected, 0, 0),
                ("z", expected, 0, 0),
            ],
        );
    }
}

#[test]
fn implicit_chain_settles_after_nba_not_before_clocked_sampling() {
    let d = load(
        "module test(input logic clk); logic q,x,y,seen;
        always @* y=x; always @* x=q;
        always @(posedge clk) begin seen <= y; q <= 1; end endmodule",
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("q", false, 0, 0, 0),
            ("x", false, 0, 0, 0),
            ("y", false, 0, 0, 0),
        ],
        &[
            ("q", 1, 0, 0),
            ("x", 1, 0, 0),
            ("y", 1, 0, 0),
            ("seen", 0, 0, 0),
        ],
    );
}

#[test]
fn implicit_chain_propagates_an_x_to_z_event() {
    let d = load(
        "module test(input logic a); logic x,y; always @* y=(x === 1'bz); always @* x=a; endmodule",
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
    row(
        &mut s,
        &d,
        &[
            ("a", false, 0, 1, 0),
            ("a", true, 0, 0, 1),
            ("x", false, 0, 1, 0),
            ("y", false, 0, 0, 0),
        ],
        &[("x", 0, 0, 1), ("y", 1, 0, 0)],
    );
}

#[test]
fn implicit_feedback_and_stateful_consumers_need_event_scheduling() {
    for (body, error) in [
        ("always @* y=x; always @* x=a ^ y;", "cycle between @*"),
        ("always @* if (x) y=a; always @* x=a;", "stateful"),
        ("always @* y=x ^ y; always @* x=a;", "stateful"),
    ] {
        let d = load(&format!(
            "module test(input logic a); logic x,y; {body} endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains(error), "{err}");
    }
}

#[test]
fn generated_static_selection_in_large_nested_array_has_no_address_expansion() {
    let d = load(
        r#"module test(input logic clk, input logic [3:0] data);
        logic [3:0] tiles[32][2]; logic [3:0] seen;
        for(genvar r=0;r<32;r++) begin
          assign tiles[r][0]=~data; assign tiles[r][1]=data;
        end
        always @(posedge clk) seen <= tiles[64'd29][1] ^ tiles[128'd30][0];
    endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    row(
        &mut s,
        &d,
        &[("clk", false, 0, 0, 0), ("clk", true, 1, 0, 0)],
        &[("seen", 15, 0, 0)],
    );
}

#[test]
fn large_symbolic_arrays_use_native_addresses() {
    for (packed, dims, sel) in [("", "[256][4]", "[a][b]"), ("[63:0]", "[256]", "[a][b]")] {
        for action in [format!("q <= mem{sel}"), format!("mem{sel} <= q")] {
            let d = load(&format!(
                "module test(input logic clk, input logic [7:0] a,b); logic {packed} mem{dims}; logic q; always @(posedge clk) {action}; endmodule"
            ));
            let s = TransitionSystem::from_design(&d).unwrap();
            let u = s
                .updates
                .iter()
                .find(|u| d.signal(u.signal).name == "mem")
                .unwrap();
            assert!(matches!(
                u.before.payload().sort(),
                vigil::symbolic::formula::Sort::Array { .. }
            ));
            let mut f = s.formula;
            let key = f.bits(if dims == "[256]" { 8 } else { 10 }, 0);
            let word = f.select(u.after.payload(), key);
            let query = Query::new(&[s.relation], &[word]).unwrap();
            for b in Backend::ALL {
                let mut cfg = Config::new(env!("CARGO_BIN_EXE_vigil"));
                cfg.backends = vec![b];
                assert_eq!(
                    Portfolio::new(cfg).unwrap().check(&query).unwrap().status,
                    Status::Sat
                );
            }
        }
    }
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
fn disjoint_comb_processes_and_continuous_fields_form_one_stateless_word() {
    let mut d = load(
        r#"
      module test(input bit clk, input logic [1:0] a,b,c);
        struct packed {logic [1:0] hi,mid,lo;} q;
        logic [5:0] seen;
        always_comb q.mid = b;
        assign q.hi = a;
        always_comb q.lo = c;
        always_ff @(posedge clk) seen <= q;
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
    assert!(!s.updates.iter().any(|u| d.signal(u.signal).name == "q"));
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("a", true, 2, 1, 0),
            ("b", true, 1, 0, 2),
            ("c", true, 3, 0, 0),
        ],
        &[("seen", 0b100111, 0b010000, 0b001000)],
    );

    // Make the continuous drive alias the procedural mid field in VIR.
    // This exercises the transition check independently of Slang diagnostics.
    let assignment = d.continuous_assignments()[0].assignment;
    let vigil::vir::ExprKind::Assignment(a) = &mut d.expressions[assignment.0 as usize].kind else {
        panic!()
    };
    let vigil::vir::LValue::Member { field, .. } = &mut a.target else {
        panic!()
    };
    *field = 1;
    assert!(
        TransitionSystem::from_design(&d)
            .unwrap_err()
            .to_string()
            .contains("overlapping continuous and procedural")
    );
}

#[test]
fn mixed_drivers_only_hold_or_clock_their_own_lanes() {
    let d = load(
        r#"
      module test(input bit clk,en, input logic d,a,b);
        logic [3:0] q, seen;
        assign q[3] = a;
        always_comb q[2] = b;
        always_latch if (en) q[1] = d;
        always_ff @(posedge clk) begin q[0] <= d; seen <= q; end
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
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("en", false, 0, 0, 0),
            ("en", true, 0, 0, 0),
            ("a", false, 1, 0, 0),
            ("a", true, 1, 0, 0),
            ("b", false, 0, 0, 0),
            ("b", true, 0, 0, 0),
            ("d", true, 0, 0, 1),
            ("q", false, 11, 0, 0),
        ],
        &[("q", 10, 0, 1), ("seen", 11, 0, 0)],
    );
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 0, 0, 0),
            ("en", false, 0, 0, 0),
            ("en", true, 1, 0, 0),
            ("a", false, 1, 0, 0),
            ("a", true, 0, 0, 0),
            ("b", false, 0, 0, 0),
            ("b", true, 1, 0, 0),
            ("d", true, 0, 1, 0),
            ("q", false, 11, 0, 0),
        ],
        &[("q", 5, 2, 0)],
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

#[test]
fn constant_selection_supports_shifts_power_comparisons_and_ternary() {
    let d = load(
        r#"module test(input logic clk, input logic [7:0] data);
            logic [7:0] q, ref_q;
            always @(posedge clk) begin
                q = 8'd0;
                for (int i = 0; i < 4; i++) begin
                    // Exercises <<, >>, >>>, **, comparisons, logical, reductions, and ?:
                    // inside constant index/slice expressions (non-folded by Slang).
                    q[(1 << i) >> 1] = data[i];
                    if (i >= 2) begin
                        q[(i > 2 ? (2 ** 2) : (32'sd8 >>> 1)) + (i - 2)] =
                            data[(i == 3 && (|i) && !(&2'b10)) ? 7 : 6];
                    end
                end
                // i=0: q[0]=data[0]; i=1: q[1]=data[1]; i=2: q[2]=data[2], q[4]=data[6];
                // i=3: q[4]=data[3], q[5]=data[7]; negative ASR: (-8 >>> 2) + 9 == 7 -> q[7]=data[4].
                q[((32'sd0 - 32'sd8) >>> 2) + 9] = data[4];
                ref_q = {data[4], 1'b0, data[7], data[3], 1'b0, data[2], data[1], data[0]};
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
            ("data", true, 0b1011_1101, 0, 0),
        ],
        &[("q", 0b1011_0101, 0, 0), ("ref_q", 0b1011_0101, 0, 0)],
    );
}

#[test]
fn flow_fork_projects_disjoint_valid_bits_through_concatenated_ports() {
    check_layout(
        load(
            r#"
        module fork2(input logic en, input logic [1:0] ready, output wire [1:0] valid);
            assign valid[0] = en & ready[1];
            assign valid[1] = en & ready[0];
        endmodule
        module test(input logic clk, en, d);
            wire a, b;
            fork2 u(en, {~a, d}, {a, b});
            logic [1:0] q, flat;
            always @(posedge clk) begin q <= {a,b}; flat <= {en & d, en & ~(en & d)}; end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn whole_struct_array_port_projects_only_the_requested_response_field() {
    check_layout(
        load(
            r#"
        typedef struct packed {logic ar_ready, r_valid;} resp_t;
        module peer(input resp_t [1:0] port_resps, output wire valid);
            assign valid = ~port_resps[0].ar_ready;
        endmodule
        module test(input logic clk, d, x);
            resp_t [1:0] resps, port_resps;
            wire valid;
            peer u(port_resps, valid);
            assign port_resps = resps;
            assign resps[1].r_valid = valid;
            assign resps[1].ar_ready = x;
            always_comb resps[0].ar_ready = d;
            assign resps[0].r_valid = 1'bz;
            logic [3:0] q, flat;
            always @(posedge clk) begin q <= port_resps; flat <= {x,~d,d,1'bz}; end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn concat_and_named_pattern_project_intersections_and_field_conversions() {
    check_layout(
        load(
            r#"
        module test(input logic clk, input logic [3:0] d);
            typedef bit [1:0] clean_t;
            typedef struct packed {logic [2:0] a; clean_t b;} pair_t;
            pair_t pair;
            wire [4:0] bus;
            assign bus = $unsigned({pair.a, d[1:0]});
            assign pair = '{b: bus[1:0], a: {pair.b,d[3]}};
            logic [4:0] q, flat;
            always @(posedge clk) begin q <= bus; flat <= {clean_t'(d[1:0]),d[3],d[1:0]}; end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn overlapping_driver_dependencies_fail_closed() {
    for (body, diagnostic) in [
        ("assign a[0] = !a[0];", "at a[0:0]"),
        ("assign a[0] = a[1]; assign a[1] = a[0];", "at a["),
        (
            "wire [3:0] b; assign a[2:0] = {b[3:2],d}; assign b[3:2] = ^a[2:0];",
            "cycle/read-before-write",
        ),
        ("assign a[2:0] = {3{^a[3:2]}};", "at a[3:2]"),
        (
            "assign a[2:0] = {3{^a[3:2]}}; assign a[3:2] = a[2:0];",
            "overlapping continuous drivers",
        ),
        ("assign a = {d, a[2], d, d};", "at a[2:2]"),
        ("assign a[0] = |a;", "at a"),
        (
            "logic [7:0] q,r; always_comb begin q[3:0] = d; r = q; q[7:4] = d; end",
            "incomplete combinational read",
        ),
        (
            "typedef struct packed {logic ready, valid;} resp_t; resp_t [1:0] bus; wire v = bus[d].valid; always_comb for (int i=0; i<2; i++) begin bus[i].valid = v; bus[i].ready = d; end",
            "cycle/read-before-write",
        ),
    ] {
        let d = load(&format!(
            "module test(input logic d); wire [3:0] a; {body} endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{body}: {err}");
    }
}

#[test]
fn indexed_field_mux_only_needs_the_final_ready_write_in_each_loop_iteration() {
    let d = load(
        r#"module test(input logic clk, input logic [1:0] sel, data);
        typedef struct packed {logic ready, valid;} resp_t;
        resp_t [1:0] bus;
        wire selected = bus[sel].ready;
        always_comb for (int i=0; i<2; i++) begin
            bus[i].valid = selected;
            bus[i].ready = data[i];
        end
        logic [3:0] q, flat;
        always @(posedge clk) begin q <= bus; flat <= {data[1],data[sel],data[0],data[sel]}; end
        endmodule"#,
    );
    check_layout(d, &[]);
}

#[test]
fn scoreboard_simple_range_reads_a_field_of_a_wide_configuration_literal() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [2:0][2:0] issue_pointer);
        typedef struct packed { logic [99:0] other; int unsigned NrIssuePorts; bit [62:0] pad; } cfg_t;
        localparam cfg_t CVA6Cfg = '{'x, 2, '0};
        wire [1:0][2:0] rvfi = issue_pointer[CVA6Cfg.NrIssuePorts-1:0];
        logic [5:0] q, flat;
        always @(posedge clk) begin q <= rvfi; flat <= issue_pointer[1:0]; end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn indexed_reads_match_individual_four_state_lanes_in_both_directions() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic signed [3:0] base,
        input logic [4:1] d, input logic [1:4] a, input bit [4:1] b);
        logic [7:0] q, flat;
        bit [1:0] two, two_ref;
        logic [3:0] sub, sub_ref;
        wire [1:0] up = d[base+:2], down = a[base-:2];
        always @(posedge clk) begin
            q <= {d[base+:2], d[base-:2], a[base+:2], a[base-:2]};
            flat <= {d[base+1], d[base], d[base], d[base-1],
                     a[base], a[base+1], a[base-1], a[base]};
            two <= a[base-:2]; two_ref <= {a[base-1], a[base]};
            sub <= {b[base+:2], up[0], down[1]};
            sub_ref <= {b[base+1], b[base], d[base], a[base-1]};
        end endmodule"#,
        ),
        &[("two", "two_ref"), ("sub", "sub_ref")],
    );
}

#[test]
fn loop_local_addresses_select_fixed_lanes_before_mux_budgeting() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [0:129] a, input logic [129:0] d);
        logic [1:0] mem[65]; logic [129:0] scratch[1]; logic [7:0] q, flat;
        always @(posedge clk) begin
            for (int i=0; i<2; ++i) begin
                mem[i+1] = a[i*2+:2];
                scratch[0][i*2+:2] = d[((i<<1)|1)-:2];
                q[i*4+:4] <= {mem[i+1], scratch[0][i*2+:2]};
            end
            flat <= {a[2:3], d[3:2], a[0:1], d[1:0]};
        end endmodule"#,
        ),
        &[],
    );
}

#[test]
fn known_builtins_concat_replication_and_inside_are_selection_constants() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [7:0] d);
        localparam logic [3:0] Sizes[2:1] = '{4,1};
        logic [7:0] q, flat;
        always @(posedge clk) begin
            q <= { {$clog2(Sizes[2][3:1]+Sizes[1][0]){d[{2'b10,1'b0}]}},
                   d[({2{2'b01}})-:$countones(7)],
                   d[(0+$onehot(4)+$onehot0(0)+$isunknown(0)+(0 && (3/0) ? (3/0) : 0))+:((4 inside {1,[3:5]})+2)] };
            flat <= {d[4],d[4],d[5:3],d[4:2]};
        end endmodule"#,
        ),
        &[],
    );
}

#[test]
fn invalid_part_selects_fail_closed() {
    for (sel, diagnostic) in [
        ("x:0", "constant expression"),
        ("x+:0", "value must be positive"),
        ("2'b0x+:1", "-Windex-oob"),
    ] {
        let src = format!(
            "module test(input logic clk, input logic [64:0] a, input logic [6:0] x); logic [1:0] q; always @(posedge clk) q <= a[{sel}]; endmodule"
        );
        let err = try_load(&src)
            .map_err(|e| e.to_string())
            .and_then(|d| TransitionSystem::from_design(&d).map_err(|e| e.to_string()))
            .unwrap_err();
        assert!(err.contains(diagnostic), "{sel}: {err}");
    }
}

#[test]
fn transition_rejects_invalid_range_operands_even_after_lowering() {
    use vigil::vir::{ExprKind, RangeSelectionKind};
    // Start with a valid lowered range; Slang normally rejects these before VIR.
    for (kind, bad_width, unknown, diagnostic) in [
        (
            RangeSelectionKind::Simple,
            false,
            false,
            "not a supported constant",
        ),
        (
            RangeSelectionKind::IndexedUp,
            true,
            false,
            "invalid indexed range width",
        ),
        (
            RangeSelectionKind::IndexedUp,
            false,
            true,
            "unknown selection/count",
        ),
    ] {
        let mut d = load(
            "module test(input logic clk, input logic [3:0] a, x); logic q; always @(posedge clk) q <= a[x+:1]; endmodule",
        );
        let literal = d.add_expr(vigil::vir::Expr {
            kind: ExprKind::Constant(BitVector {
                width: BitWidth(2),
                value: vec![0],
                x_mask: vec![u64::from(unknown)],
                z_mask: vec![0],
            }),
            ty: VirType::Integral {
                width: BitWidth(2),
                signed: false,
                four_state: true,
            },
            source: None,
        });
        let selection = d
            .expressions
            .iter_mut()
            .find_map(|expr| match &mut expr.kind {
                ExprKind::RangeSelect { selection, .. } => Some(selection),
                _ => None,
            })
            .unwrap();
        selection.kind = kind;
        if bad_width || kind == RangeSelectionKind::Simple {
            selection.right = literal;
        }
        if unknown {
            selection.left = literal;
        }
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{err}");
    }
}

#[test]
fn indexed_read_checks_order_and_evaluates_each_operand_once() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [3:0] data, x);
        typedef logic [3:0] word;
        function automatic word identity(input word v); return v; endfunction
        logic [9:0] q, flat;
        always @(posedge clk) begin
            automatic word src = data, addr = x;
            automatic logic [1:0] pick = identity(src++)[addr++ +:2];
            q <= {pick,src,addr}; flat <= {data[x+1],data[x],4'(data+1),4'(x+1)};
        end endmodule"#,
        ),
        &[],
    );
    let d = load(
        "module test(input logic clk); logic [3:0] i, q; always @(posedge clk) begin i=0; q <= i[i++ +:2]; end endmodule",
    );
    let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
    assert!(err.contains("order-dependent"), "{err}");
}

#[test]
fn unpacked_address_followed_by_wide_packed_part_select() {
    for dims in ["[8]", "[9]"] {
        let d = load(&format!(
            "module test(input logic clk, input logic [3:0] x,y); logic [255:0] mem{dims}; logic [1:0] q; always @(posedge clk) q <= mem[x][y+:2]; endmodule"
        ));
        TransitionSystem::from_design(&d).unwrap();
    }
}

#[test]
fn constant_widths_reject_unknown_operands_and_oversized_arithmetic() {
    for (width, diagnostic) in [
        ("($isunknown(1'bx)+1)", "unknown selection/count"),
        ("($isunknown(3/0)+1)", "unknown selection/count"),
        ("($isunknown(3%0)+1)", "unknown selection/count"),
        ("(64'd1+64'd1)", "oversized selection/count constant"),
    ] {
        let d = load(&format!(
            "module test(input logic clk, input logic [3:0] a, x); logic [1:0] q; always @(posedge clk) q <= a[x+:{width}]; endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{err}");
    }
}

#[test]
fn masked_sram_port_has_one_store_and_preserves_every_unwritten_bit() {
    for (unit, op) in [(8, "<="), (1, "=")] {
        let count = 64 / unit;
        let d = load(&format!(
            r#"module test(
                input bit clk,
                input bit [7:0] addr,
                input bit [63:0] data,
                input bit [{}:0] en
            );
                bit [63:0] mem[256];
                always @(posedge clk)
                    for (int j = 0; j < {count}; j++)
                        if (en[j])
                            mem[addr][j*{unit}+:{unit}] {op} data[j*{unit}+:{unit}];
            endmodule"#,
            count - 1
        ));
        let mut s = TransitionSystem::from_design(&d).unwrap();
        let u = &s
            .updates
            .iter()
            .find(|u| d.signal(u.signal).name == "mem")
            .unwrap();
        let dag = s.formula.describe(&[u.value.payload()]);
        assert_eq!(dag.matches(" = store(").count(), 1, "{unit}-bit lanes");
        assert_eq!(dag.matches(" = select(").count(), 1);
        let addr = value(&s, &d, "addr", true).payload();
        let en = value(&s, &d, "en", true).payload();
        let data = value(&s, &d, "data", true).payload();
        let clk = value(&s, &d, "clk", false);
        let sampled = value(&s, &d, "clk", true);
        let f = &mut s.formula;
        let old = f.select(u.before.payload(), addr.clone());
        let mut mask = None;
        for i in (0..count).rev() {
            let en = f.extract(en.clone(), i, i);
            let bits = f.resize(en, unit, true);
            mask = Some(match mask {
                Some(high) => f.concat(high, bits),
                None => bits,
            });
        }
        let mask = mask.unwrap();
        let data = f.bv("bvand", data, mask.clone());
        let keep = f.bv_not(mask);
        let old = f.bv("bvand", old, keep);
        let word = f.bv("bvor", old, data);
        let probe = f.input("probe_address".into(), 8);
        let hit = f.eq(probe.clone(), addr);
        let unchanged = f.select(u.before.payload(), probe.clone());
        let expected = f.ite(hit, word, unchanged);
        let actual = f.select(u.after.payload(), probe);
        let hi = f.is_true(sampled);
        let before = f.is_true(clk);
        let lo = f.not(before);
        // Eight independent byte equalities cover the complete arbitrary word;
        // this avoids forcing cvc5 to branch over 64 independent enable bits.
        for low in (0..64).step_by(8) {
            let lhs = f.extract(actual.clone(), low + 7, low);
            let rhs = f.extract(expected.clone(), low + 7, low);
            let eq = f.eq(lhs, rhs);
            let wrong = f.not(eq);
            let q = Query::new(&[s.relation.clone(), hi.clone(), lo.clone(), wrong], &[]).unwrap();
            let mut text = vec![];
            q.write_smt2(&mut text).unwrap();
            assert!(text.starts_with(b"(set-logic QF_ABV)"));
            for b in Backend::ALL {
                let mut cfg = Config::new(env!("CARGO_BIN_EXE_vigil"));
                cfg.backends = vec![b];
                assert_eq!(
                    Portfolio::new(cfg).unwrap().check(&q).unwrap().status,
                    Status::Unsat,
                    "{op} / {b:?}"
                );
            }
        }
    }
}

#[test]
fn mixed_record_array_initial_rails_are_structural() {
    use vigil::symbolic::{
        formula::Sort,
        transition::{InitialOptions, Uninitialized},
    };
    let d = load(
        r#"module test;
            typedef struct { logic [2:0] hi; bit [1:0] mid; logic lo; } rec;
            rec entries[-3:253];
        endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let u = s.updates[0].clone();
    assert_eq!(
        u.before.payload().sort(),
        Sort::Array {
            index: 9,
            element: 6
        }
    );
    assert_eq!(
        u.before.special().sort(),
        Sort::Array {
            index: 9,
            element: 4
        }
    );
    for uninitialized in [Uninitialized::LanguageDefault, Uninitialized::SymbolicBits] {
        let init = s
            .initial_state(
                &d,
                &InitialOptions {
                    uninitialized,
                    ..Default::default()
                },
            )
            .unwrap()
            .predicate;
        let leaf = u
            .before
            .array_leaf(&mut s.formula, &d.signal(u.signal).ty, 256)
            .unwrap();
        let spec = s.formula.bits(
            6,
            if uninitialized == Uninitialized::LanguageDefault {
                0b111001
            } else {
                0
            },
        );
        let ok = s.formula.eq(leaf.special(), spec);
        let wrong = s.formula.not(ok);
        let p = s.formula.bits(
            6,
            if uninitialized == Uninitialized::LanguageDefault {
                0
            } else {
                63
            },
        );
        let possible = s.formula.eq(leaf.payload(), p);
        for b in Backend::ALL {
            let mut cfg = Config::new(env!("CARGO_BIN_EXE_vigil"));
            cfg.backends = vec![b];
            let solver = Portfolio::new(cfg).unwrap();
            for (clause, status) in [(&possible, Status::Sat), (&wrong, Status::Unsat)] {
                assert_eq!(
                    solver
                        .check(&Query::new(&[init.clone(), clause.clone()], &[]).unwrap())
                        .unwrap()
                        .status,
                    status
                );
            }
        }
    }
}

#[test]
fn partial_dimension_copies_preserve_declaration_order_at_symbolic_addresses() {
    let d = load(
        r#"module test(input bit clk, input bit [7:0] addr, input bit [1:0] col);
            bit [7:0] m[256][3:0], row[-2:1], seen;
            always @(posedge clk) begin
                row <= m[addr];
                m[addr] <= row;
                seen <= m[addr][col];
            end
        endmodule"#,
    );
    let s = TransitionSystem::from_design(&d).unwrap();
    let mut f = s.formula.clone();
    let get = |name: &str| {
        s.updates
            .iter()
            .find(|u| d.signal(u.signal).name == name)
            .unwrap()
    };
    let addr = value(&s, &d, "addr", true).payload();
    let col = value(&s, &d, "col", true).payload();
    let off = f.bv_not(col);
    let key = f.concat(addr, off.clone());
    let old = f.select(get("m").before.payload(), key.clone());
    let new = f.select(get("m").after.payload(), key);
    let row = f.select(get("row").before.payload(), off.clone());
    let next_row = f.select(get("row").after.payload(), off);
    let a = f.eq(old.clone(), next_row);
    let b = f.eq(row, new);
    let c = f.eq(old, get("seen").after.payload());
    let both = f.and(a, b);
    let all = f.and(both, c);
    let wrong = f.not(all);
    let pre = f.is_true(value(&s, &d, "clk", false));
    let lo = f.not(pre);
    let hi = f.is_true(value(&s, &d, "clk", true));
    let q = Query::new(&[s.relation, hi, lo, wrong], &[]).unwrap();
    for b in Backend::ALL {
        let mut cfg = Config::new(env!("CARGO_BIN_EXE_vigil"));
        cfg.backends = vec![b];
        assert_eq!(
            Portfolio::new(cfg).unwrap().check(&q).unwrap().status,
            Status::Unsat
        );
    }
}

#[test]
fn unrolled_comb_array_can_be_read_as_a_complete_snapshot() {
    let d = load(
        r#"module test(input logic clk, input logic [1:0] a);
            logic tmp[3], q[3];
            always_comb begin
                tmp[0] = a[0];
                tmp[1] = a[1];
                tmp[2] = 1;
                q = tmp;
            end
            logic [2:0] seen;
            always @(posedge clk) seen <= {q[0], q[1], q[2]};
        endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    assert!(s.updates.iter().all(|u| d.signal(u.signal).name != "tmp"));
    row(
        &mut s,
        &d,
        &[
            ("clk", false, 0, 0, 0),
            ("clk", true, 1, 0, 0),
            ("a", true, 1, 0, 0),
        ],
        &[("seen", 5, 0, 0)],
    );
}

#[test]
fn initial_loop_stores_at_declaration_offsets() {
    let d = load(
        r#"module test;
            logic [7:0] mem[127:-128];
            initial for (int i = -128; i <= 127; i++) mem[i] = 8'(i);
        endmodule"#,
    );
    let mut s = TransitionSystem::from_design(&d).unwrap();
    let initial = s.initial_state(&d, &Default::default()).unwrap().predicate;
    let key = s.formula.input("arbitrary_key".into(), 8);
    let p = s.formula.select(s.updates[0].before.payload(), key.clone());
    let sp = s.formula.select(s.updates[0].before.special(), key.clone());
    let zero = s.formula.bits(8, 0);
    let known = s.formula.eq(sp, zero);
    let left = s.formula.bits(8, 127);
    let expected = s.formula.bv("bvsub", left, key);
    let ok = s.formula.eq(p, expected);
    let all = s.formula.and(ok, known);
    let wrong = s.formula.not(all);
    for b in Backend::ALL {
        let mut cfg = Config::new(env!("CARGO_BIN_EXE_vigil"));
        cfg.backends = vec![b];
        let solver = Portfolio::new(cfg).unwrap();
        for (roots, status) in [
            (vec![initial.clone()], Status::Sat),
            (vec![initial.clone(), wrong.clone()], Status::Unsat),
        ] {
            assert_eq!(
                solver
                    .check(&Query::new(&roots, &[]).unwrap())
                    .unwrap()
                    .status,
                status
            );
        }
    }
}

#[test]
fn streaming_order_alignment_and_four_state_conversion() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [31:0] x);
        localparam logic [5:0] slang_rem = {<<4 {6'b11_0101}};
        logic [5:0] rem, rem_ref;
        logic [3:0] rev, rev_ref;
        logic [31:0] q, flat, nested, nested_ref;
        logic [11:0] multi, multi_ref, padded, padded_ref;
        bit [11:0] clean, clean_ref;
        always @(posedge clk) begin
            rev <= {<< {x[3:0]}}; rev_ref <= {x[0],x[1],x[2],x[3]};
            q <= {<<8 {x}}; flat <= {x[7:0],x[15:8],x[23:16],x[31:24]};
            nested <= {<<8 {{<<4 {x}}}};
            nested_ref <= {x[27:24],x[31:28],x[19:16],x[23:20],x[11:8],x[15:12],x[3:0],x[7:4]};
            rem <= {<<4 {6'b11_0101}}; rem_ref <= slang_rem;
            multi <= {>> {x[5:0],x[27:22]}}; multi_ref <= {x[5:0],x[27:22]};
            padded <= {<<4 {x[7:0]}}; padded_ref <= {x[3:0],x[7:4],4'b0};
            clean <= {<<4 {x[7:0]}}; clean_ref <= {x[3:0],x[7:4],4'b0};
        end endmodule"#,
        ),
        &[
            ("rem", "rem_ref"),
            ("rev", "rev_ref"),
            ("nested", "nested_ref"),
            ("multi", "multi_ref"),
            ("padded", "padded_ref"),
            ("clean", "clean_ref"),
        ],
    );
}

#[test]
fn streaming_rejects_with_ranges_unpacked_operands_and_conflicting_effects() {
    for (rhs, diagnostic) in [
        (
            "{>> {a with [0+:2]}}",
            "streaming concatenation with-range is not supported",
        ),
        ("{>> {a}}", "unpacked aggregate"),
        ("{>> {i++,i}}", "order-dependent expression side effects"),
    ] {
        let d = load(&format!(
            "module test(input logic clk); logic [3:0] a[2]; logic [7:0] q; always @(posedge clk) begin automatic logic [3:0] i=0; q <= {rhs}; end endmodule"
        ));
        let err = TransitionSystem::from_design(&d).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{rhs}: {err}");
    }
}

#[test]
fn indexed_reads_with_element_stride_and_negative_bounds() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic signed [71:0] idx,
        input logic [7:0][15:0] words, input logic [-4:3] a);
        logic [31:0] q, flat; logic [3:0] neg, neg_ref;
        always @(posedge clk) begin
            q <= words[idx+:2];
            flat <= idx >= -1 && idx <= 7 ? {words[int'(idx)+1],words[int'(idx)]} : 'x;
            neg <= {a[idx+:2],a[idx-:2]};
            neg_ref <= idx >= -5 && idx <= 4 ? {a[int'(idx)],a[int'(idx)+1],a[int'(idx)-1],a[int'(idx)]} : 'x;
        end endmodule"#,
        ),
        &[("neg", "neg_ref")],
    );
}

#[test]
fn wide_part_selects_have_constant_size_dags_and_exact_padded_edges() {
    for n in [128, 256] {
        for asc in [false, true] {
            let hi = n - 1;
            let decl = if asc {
                format!("0:{hi}")
            } else {
                format!("{hi}:0")
            };
            let d = load(&format!(
                r#"module test(input logic clk, input logic signed [15:0] idx);
                wire [{decl}] data = {{{}{{4'b10zx}}}};
                logic [3:0] up, down; bit [3:0] clean;
                always @(posedge clk) begin up <= data[idx+:4]; down <= data[idx-:4]; clean <= data[idx+:4]; end
                endmodule"#,
                n / 4
            ));
            let mut s = TransitionSystem::with_options(
                &d,
                &[],
                vigil::symbolic::transition::TransitionOptions {
                    input_domain: vigil::symbolic::transition::InputDomain::FourState,
                    ..Default::default()
                },
            )
            .unwrap();
            let up = s.events[0]
                .updates
                .iter()
                .find(|(id, _)| d.signal(**id).name == "up")
                .unwrap()
                .1;
            let dag = s.formula.describe(&[up.payload(), up.special()]);
            assert_eq!(dag.matches(" = bvlshr(").count(), 2);
            assert!(
                dag.matches(" = ite(").count() == 2 && dag.lines().count() < 50,
                "{dag}"
            );
            for (idx, x, z) in [
                (-20, 0, 0),
                (-1, 0, 0),
                (0, 0, 0),
                (n - 1, 0, 0),
                (n, 0, 0),
                (n + 20, 0, 0),
                (3, 1, 0),
                (3, 0, 1),
            ] {
                let window = |up: bool| {
                    let mut rails = (0, 0, 0);
                    for k in 0..4 {
                        let i = idx + if up { k } else { k - 3 };
                        let mask = 1 << if asc { 3 - k } else { k };
                        if x != 0 || z != 0 || !(0..n).contains(&i) {
                            rails.1 |= mask;
                        } else {
                            match (if asc { hi - i } else { i }) % 4 {
                                3 => rails.0 |= mask,
                                1 => rails.2 |= mask,
                                0 => rails.1 |= mask,
                                _ => (),
                            }
                        }
                    }
                    rails
                };
                let (a, b, c) = window(true);
                let (e, f, g) = window(false);
                row(
                    &mut s,
                    &d,
                    &[
                        ("clk", false, 0, 0, 0),
                        ("clk", true, 1, 0, 0),
                        ("idx", true, (idx as u16 as u64) & !(x | z), x, z),
                    ],
                    &[("up", a, b, c), ("down", e, f, g), ("clean", a, 0, 0)],
                );
            }
        }
    }
}

#[test]
fn bare_integral_stream_cast_pads_and_rejects_narrowing() {
    use vigil::vir::{ConversionKind, ExprKind};
    let d = load(
        r#"module test(input logic clk, input logic [7:0] x);
        logic [11:0] q, flat; always @(posedge clk) begin q <= {<<4 {x}}; flat <= {x[3:0],x[7:4],4'b0}; end endmodule"#,
    );
    let mut bare = d.clone();
    let cast = bare
        .expressions
        .iter()
        .position(|e| {
            matches!(
                e.kind,
                ExprKind::Cast {
                    kind: ConversionKind::StreamingConcat,
                    ..
                }
            )
        })
        .unwrap();
    let ExprKind::Cast { value, .. } = bare.expressions[cast].kind else {
        unreachable!()
    };
    bare.expressions[cast].kind = bare.expression(value).kind.clone();
    check_layout(bare, &[]);
    let mut narrow = d;
    narrow.expressions[cast].ty = VirType::Integral {
        width: BitWidth(7),
        signed: false,
        four_state: true,
    };
    let err = TransitionSystem::from_design(&narrow)
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("streaming concatenation wider than destination"),
        "{err}"
    );
}

#[test]
fn loop_exit_priority_encoder_and_independent_output_slice() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [3:0] valid, seed);
        logic [3:0] enc, sibling, q, flat;
        wire [3:0] fallback = sibling;
        always_comb begin
            enc = fallback;
            for (int i=0; i<4; i++) if (valid[i]) begin enc = i; break; end
            sibling = seed;
        end
        always_ff @(posedge clk) begin
            q <= enc;
            if (valid[0]) flat <= 0;
            else if (valid[1]) flat <= 1;
            else if (valid[2]) flat <= 2;
            else if (valid[3]) flat <= 3;
            else flat <= seed;
        end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn loop_exit_nested_scopes_and_function_frame() {
    check_layout(
        load(
            r#"module test(input logic clk, input logic [2:0] skip, stop,
                                      input logic [1:0] hit);
        function automatic logic [7:0] scan(input logic [2:0] skip, stop, input logic [1:0] hit);
            logic [7:0] acc = 0;
            for (int i=0; i<3; i++) begin
                acc = acc + 1;
                if (skip[i]) continue;
                for (int j=0; j<2; j++) begin
                    if (hit[j]) break;
                    acc = acc + 2;
                end
                if (stop[i]) begin automatic int bonus = i+1; acc = acc + bonus; break; end
                acc = acc + 8;
            end
            return acc;
        endfunction
        logic [7:0] q, flat;
        always_ff @(posedge clk) begin
            automatic int inner, acc;
            automatic bit done;
            inner = 4;
            if (hit[1]) inner = 2;
            if (hit[0]) inner = 0;
            done = 0; acc = 0;
            for (int i=0; i<3; i++) if (!done) begin
                acc = acc + 1;
                if (skip[i] !== 1'b1) begin
                    acc = acc + inner;
                    if (stop[i]) begin acc = acc + i+1; done = 1; end
                    else acc = acc + 8;
                end
            end
            flat <= acc;
            q <= scan(skip, stop, hit);
        end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn loop_exit_case_priority_preserves_scheduled_writes() {
    for (op, first, second, hit, skip) in [
        (
            "casez",
            "2'b1?",
            "2'b?1",
            "(sel[1] === 1'b1 || sel[1] === 1'bz)",
            "(sel[0] === 1'b1 || sel[0] === 1'bz)",
        ),
        (
            "unique case",
            "2'b10",
            "2'b01",
            "(sel === 2'b10)",
            "(sel === 2'b01)",
        ),
        (
            "case",
            "[2:3]",
            "2'b01",
            "(sel inside {[2:3]})",
            "(sel inside {2'b01})",
        ),
    ] {
        let inside = if op == "case" { "inside" } else { "" };
        check_layout(
            load(&format!(
                r#"module test(input logic clk, input logic [5:0] tags);
            logic [3:0] q, flat;
            always_ff @(posedge clk) begin
                for (int i=0; i<3; i++) begin
                    automatic logic [1:0] sel = tags[2*i+:2];
                    q[3] <= sel[0];
                    {op} (sel) {inside}
                        {first}: begin q[1:0] <= i; break; end
                        {second}: continue;
                        default: ;
                    endcase
                    q[2:0] <= {{1'b1, sel}};
                end
            end
            always_ff @(posedge clk) begin
                automatic bit done = 0;
                for (int i=0; i<3; i++) if (!done) begin
                    automatic logic [1:0] sel = tags[2*i+:2];
                    flat[3] <= sel[0];
                    if ({hit}) begin flat[1:0] <= i; done = 1; end
                    else if ({skip}) ;
                    else flat[2:0] <= {{1'b1, sel}};
                end
            end
            endmodule"#
            )),
            &[],
        );
    }
}

#[test]
fn loop_exit_unconditional_break_skips_tail_and_step() {
    check_layout(
        load(
            r#"module test(input logic clk);
        logic [3:0] q, flat;
        always_ff @(posedge clk) begin
            automatic int i;
            for (i=0; i<3; i++) begin
                q <= 8;
                break;
                q <= 0;
            end
            q[1:0] <= i;
            flat <= 8;
        end
        endmodule"#,
        ),
        &[],
    );
}

#[test]
fn loop_exits_cannot_escape_a_foreach_or_a_top_level_statement() {
    use vigil::vir::Statement;
    for (keyword, exit) in [
        ("break", Statement::Break),
        ("continue", Statement::Continue),
    ] {
        // Foreach is unrolled during lowering. Its exits must not bind to the outer for.
        let err = try_load(&format!(
            "module test(input logic clk, input logic [1:0] a, output logic q);
            always_ff @(posedge clk) for (int j=0; j<2; j++) foreach (a[i]) begin
                if (a[i]) {keyword}; q <= a[i];
            end endmodule"
        ))
        .unwrap_err();
        assert!(
            err.to_string().contains("foreach body control flow"),
            "{err}"
        );

        // Slang normally rejects free-standing exits. Exercise the VIR boundary directly.
        let mut d = load(
            "module test(input logic clk, output logic q);
            always_ff @(posedge clk) begin ; q <= 0; end endmodule",
        );
        *d.statements
            .iter_mut()
            .find(|s| matches!(s, Statement::Empty))
            .unwrap() = exit;
        let err = TransitionSystem::from_design(&d).unwrap_err();
        assert!(
            err.to_string().contains("break/continue outside for loop"),
            "{err}"
        );
    }
}
