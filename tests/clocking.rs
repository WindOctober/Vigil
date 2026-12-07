use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::{InitialOptions, TransitionSystem};
use vigil::vir::Design;

const MODEL: &str = r#"(* vig_target="Goal" *) module Certificate;
    (* vig_node, vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge, vig_from="Any", vig_to="Any" *) property Step; 1'b1; endproperty
    (* vig_rank, vig_region="Any" *) property Rank; q == 0 ? 3'd0 : 3'd4 - 3'(q); endproperty
endmodule"#;

fn load(source: &str) -> (tempfile::TempDir, CompileRequest, LoweredModel) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    let request = CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["test".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    };
    let loaded = lower_with_model(&request, MODEL, "certificate.sva").unwrap();
    (dir, request, loaded)
}

fn solver(backend: Backend) -> Portfolio {
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    config.backends = vec![backend];
    Portfolio::new(config).unwrap()
}

fn status(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let answer = solver(backend)
            .check(&Query::new(assertions, &[]).unwrap())
            .unwrap();
        assert_eq!(answer.status, expected, "{backend:?}: {answer:?}");
    }
}

fn equal(f: &mut Formula, a: Logic, value: u64) -> BoolTerm {
    let b = f.logic_known(a.width(), value, a.signed());
    f.same_value(a, b)
}

fn input(s: &TransitionSystem, design: &Design, name: &str) -> (Logic, Logic) {
    let i = s
        .inputs
        .iter()
        .find(|i| design.signal(i.signal).name == name)
        .unwrap();
    (i.before.clone(), i.sampled.clone())
}

fn update(s: &TransitionSystem, design: &Design, name: &str) -> (Logic, Logic) {
    let u = s
        .updates
        .iter()
        .find(|u| design.signal(u.signal).name == name)
        .unwrap();
    (u.before.clone(), u.after.clone())
}

#[test]
fn synchronous_edges_hold_inputs_while_preparation_preserves_async_reset() {
    let (_, _, loaded) = load(
        r#"module test(input logic clk, rst_n, input logic [1:0] data);
        logic [1:0] q;
        bit falling;
        always_ff @(posedge clk or negedge rst_n)
            if (!rst_n) q <= 0; else q <= data;
        always_ff @(negedge clk) falling <= ~falling;
        Goal: assert property (@(posedge clk) s_eventually (q == 0));
    endmodule"#,
    );
    let design = &loaded.design.design;
    let mut s = TransitionSystem::with_options(
        design,
        &[],
        vigil::symbolic::transition::TransitionOptions {
            input_domain: vigil::symbolic::transition::InputDomain::FourState,
            ..Default::default()
        },
    )
    .unwrap();
    let raw = s.relation.clone();
    s.schedule_clocks(design, &["clk".into()]).unwrap();
    assert!(s.clocking_info(design).unwrap().clocks[0].signal == "clk");
    let schedule =
        vigil::environment::step_constraints(design, loaded.graph.contract(), &mut s).unwrap();
    let (c0, c1) = input(&s, design, "clk");
    let (r0, r1) = input(&s, design, "rst_n");
    let (d0, d1) = input(&s, design, "data");
    let (q0, q1) = update(&s, design, "q");
    let (f0, f1) = update(&s, design, "falling");
    // Both edges use prepared inputs. Reset may already be active on either edge.
    for (clock, reset, expected_q, expected_f) in
        [(0, 1, 3, 0), (1, 1, 2, 1), (0, 0, 0, 0), (1, 0, 2, 1)]
    {
        let mut premises = vec![raw.clone(), schedule.clone()];
        for (value, bits) in [
            (c0.clone(), clock),
            (c1.clone(), 1 - clock),
            (r0.clone(), reset),
            (r1.clone(), reset),
            (q0.clone(), 2),
            (f0.clone(), 0),
            (d0.clone(), 3),
            (d1.clone(), 3),
        ] {
            premises.push(equal(&mut s.formula, value, bits));
        }
        status(&premises, Status::Sat);
        let q_ok = equal(&mut s.formula, q1.clone(), expected_q);
        let f_ok = equal(&mut s.formula, f1.clone(), expected_f);
        let correct = s.formula.and(q_ok, f_ok);
        premises.push(s.formula.not(correct));
        status(&premises, Status::Unsat);
    }
    // Preparation holds the clock, permits new data, and leaves clocked storage intact.
    let hold = s.formula.same_value(c0.clone(), c1.clone());
    status(&[raw.clone(), hold.clone()], Status::Sat);
    let preparation = vec![
        raw.clone(),
        schedule.clone(),
        hold.clone(),
        equal(&mut s.formula, r0.clone(), 1),
        equal(&mut s.formula, r1.clone(), 1),
        equal(&mut s.formula, d0.clone(), 1),
        equal(&mut s.formula, d1.clone(), 3),
    ];
    status(&preparation, Status::Sat);
    let preserved = s.formula.same_value(q0.clone(), q1.clone());
    let mut violation = preparation;
    violation.push(s.formula.not(preserved));
    status(&violation, Status::Unsat);
    // An asynchronous reset can fire during preparation, with the clock held.
    let mut reset = vec![
        raw.clone(),
        schedule.clone(),
        hold,
        equal(&mut s.formula, r0, 1),
        equal(&mut s.formula, r1, 0),
        equal(&mut s.formula, d0.clone(), 3),
        equal(&mut s.formula, d1.clone(), 3),
    ];
    status(&reset, Status::Sat);
    let cleared = equal(&mut s.formula, q1, 0);
    reset.push(s.formula.not(cleared));
    status(&reset, Status::Unsat);
    // Neither data nor reset may change in the same atomic step as the clock.
    let same_clock = s.formula.same_value(c0.clone(), c1.clone());
    let toggles = s.formula.not(same_clock);
    let same_data = s.formula.same_value(d0.clone(), d1.clone());
    let changed = s.formula.not(same_data);
    status(
        &[raw.clone(), schedule.clone(), toggles.clone(), changed],
        Status::Unsat,
    );
    // Stability preserves both four-state rails, without assuming known data.
    for (keep_x, expected) in [(true, Status::Sat), (false, Status::Unsat)] {
        let x = s.formula.logic_x(2, false);
        let after = if keep_x {
            x.clone()
        } else {
            s.formula.logic_z(2, false)
        };
        let before = s.formula.same_value(d0.clone(), x);
        let after = s.formula.same_value(d1.clone(), after);
        status(
            &[
                raw.clone(),
                schedule.clone(),
                toggles.clone(),
                before,
                after,
            ],
            expected,
        );
    }
    for clock in [c0, c1] {
        let unknown = s.formula.bits(1, 1);
        let unknown = s.formula.eq(clock.special(), unknown);
        status(&[raw.clone(), unknown.clone()], Status::Sat);
        status(&[raw.clone(), unknown, schedule.clone()], Status::Unsat);
    }
}

#[test]
fn four_global_steps_complete_a_single_clock_cycle() {
    let (_, _, loaded) = load(
        r#"module test(input logic clk);
        bit [1:0] q = 0;
        bit falling = 0;
        always_ff @(posedge clk) q <= q + 1'b1;
        always_ff @(negedge clk) falling <= ~falling;
        Goal: assert property (@(posedge clk) s_eventually (q == 0));
    endmodule"#,
    );
    let d = &loaded.design.design;
    let mut steps = Vec::new();
    let mut base = Vec::new();
    let f = &mut Formula::default();
    for _ in 0..4 {
        let mut step = TransitionSystem::from_design(d).unwrap();
        step.schedule_clocks(d, &["clk".into()]).unwrap();
        base.push(step.relation.clone());
        base.push(step.clock_constraints().1);
        steps.push(step);
    }
    for pair in steps.windows(2) {
        base.push(f.same_value(input(&pair[0], d, "clk").1, input(&pair[1], d, "clk").0));
        for name in ["q", "falling"] {
            base.push(f.same_value(update(&pair[0], d, name).1, update(&pair[1], d, name).0));
        }
        base.push(
            f.eq(
                pair[0].clock_model.as_ref().unwrap().clocks[0].next.clone(),
                pair[1].clock_model.as_ref().unwrap().clocks[0]
                    .current
                    .clone(),
            ),
        );
    }
    base.push(equal(f, update(&steps[0], d, "q").0, 0));
    base.push(equal(f, update(&steps[0], d, "falling").0, 0));
    let a0 = input(&steps[0], d, "clk").0;
    let b1 = input(&steps[3], d, "clk").1;
    let q2 = update(&steps[3], d, "q").1;
    let f2 = update(&steps[3], d, "falling").1;
    for phase in [0, 1] {
        let mut premises = base.clone();
        premises.push(equal(f, a0.clone(), phase));
        status(&premises, Status::Sat);
        let phase_ok = f.same_value(a0.clone(), b1.clone());
        let q_ok = equal(f, q2.clone(), 1);
        let f_ok = equal(f, f2.clone(), 1);
        let correct = f.and(q_ok, f_ok);
        let correct = f.and(correct, phase_ok);
        premises.push(f.not(correct));
        status(&premises, Status::Unsat);
    }
    // With advancement forced by the single time base, consecutive equal
    // phases are impossible; another clock cannot advance in its place.
    let mut stalled = base;
    let zero = f.bits(2, 0);
    stalled.push(
        f.eq(
            steps[0].clock_model.as_ref().unwrap().clocks[0]
                .current
                .clone(),
            zero.clone(),
        ),
    );
    stalled.push(
        f.eq(
            steps[1].clock_model.as_ref().unwrap().clocks[0]
                .current
                .clone(),
            zero,
        ),
    );
    status(&stalled, Status::Unsat);
}

#[test]
fn reset_prefix_uses_raw_events_and_only_the_released_boundary_gets_scheduled() {
    let (_, _, loaded) = load(
        r#"module test(input logic clk, rst_n);
        logic [1:0] q;
        always_ff @(negedge rst_n or posedge clk)
            if (!rst_n) q <= 2'd2; else q <= q + 1'b1;
        Goal: assert property (@(posedge clk) s_eventually (q == 0));
    endmodule"#,
    );
    let d = &loaded.design.design;
    let mut s = TransitionSystem::from_design(d).unwrap();
    s.schedule_clocks(d, &["clk".into()]).unwrap();
    let reset = d.signals().iter().find(|v| v.name == "rst_n").unwrap().id;
    let initial = s
        .initial_state(
            d,
            &InitialOptions {
                after_reset: Some(reset),
                reset_active_level: Some(false),
                ..Default::default()
            },
        )
        .unwrap();
    let (q, _) = update(&s, d, "q");
    let (r, _) = input(&s, d, "rst_n");
    let (clock, _) = input(&s, d, "clk");
    let special = s.formula.bits(1, 1);
    let unknown_clock = s.formula.eq(clock.special(), special);
    status(&[initial.predicate.clone(), unknown_clock], Status::Unsat);
    let edge_phase = s.formula.bits(2, 1);
    let starts_at_edge = s.formula.eq(
        s.clock_model.as_ref().unwrap().clocks[0].current.clone(),
        edge_phase,
    );
    status(&[initial.predicate.clone(), starts_at_edge], Status::Sat);
    for phase in [0, 1] {
        let mut premises = vec![
            initial.predicate.clone(),
            equal(&mut s.formula, clock.clone(), phase),
        ];
        status(&premises, Status::Sat);
        let seed = equal(&mut s.formula, q.clone(), 2);
        let released = equal(&mut s.formula, r.clone(), 1);
        let correct = s.formula.and(seed, released);
        premises.push(s.formula.not(correct));
        status(&premises, Status::Unsat);
    }
}

#[test]
fn independent_clocks_are_not_silently_locked_together() {
    let (_, _, loaded) = load(
        r#"module test(input bit clk, other);
        bit [1:0] q;
        bit aux;
        always_ff @(posedge clk) q <= q + 1'b1;
        always_ff @(posedge other) aux <= ~aux;
        Goal: assert property (@(posedge clk) s_eventually (q == 0));
        ClockProgress: assume property (@(posedge clk) s_nexttime 1'b1);
    endmodule"#,
    );
    let d = &loaded.design.design;
    let mut s = TransitionSystem::with_expressions(d, &loaded.graph.state_expressions()).unwrap();
    s.schedule_clocks(d, &["clk".into(), "other".into()])
        .unwrap();
    let (c0, c1) = input(&s, d, "clk");
    let (o0, o1) = input(&s, d, "other");
    let (_, schedule) = s.clock_constraints();
    // One clock may stay unchanged while the other rises; simultaneous edges also remain legal.
    for new_other in [0, 1] {
        status(
            &[
                s.relation.clone(),
                schedule.clone(),
                equal(&mut s.formula, c0.clone(), 0),
                equal(&mut s.formula, c1.clone(), 1),
                equal(&mut s.formula, o0.clone(), 0),
                equal(&mut s.formula, o1.clone(), new_other),
            ],
            Status::Sat,
        );
    }
}

#[test]
fn clock_names_bind_to_real_inputs_without_discovery_or_fallback() {
    let (_, _, loaded) = load(
        r#"module test(input logic tick, input logic [1:0] data);
        bit [1:0] q = 0;
        always_ff @(posedge tick) q <= q + 1'b1;
        Goal: assert property (@(posedge tick) s_eventually (q == 0));
    endmodule"#,
    );
    let d = &loaded.design.design;
    for (names, message) in [
        (vec![], "specify the clock"),
        (vec!["clk".into()], "input not found"),
        (vec!["q".into()], "input not found"),
        (vec!["data".into()], "scalar external input"),
    ] {
        let mut s =
            TransitionSystem::with_expressions(d, &loaded.graph.state_expressions()).unwrap();
        let error = s.schedule_clocks(d, &names).unwrap_err();
        assert!(error.to_string().contains(message), "{error}");
    }
    let mut s = TransitionSystem::with_expressions(d, &loaded.graph.state_expressions()).unwrap();
    s.schedule_clocks(d, &["tick".into()]).unwrap();
    let initial = s.initial_state(d, &Default::default()).unwrap().predicate;
    status(&[initial], Status::Sat);
}

#[test]
fn change_phase_requires_the_owning_time_base_to_advance() {
    let (_, _, loaded) = load(
        r#"module test(input bit clk, other, data, rst_n);
        bit [1:0] q; always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= 0; else q <= data;
        Goal: assert property (@(posedge clk) s_eventually (q == 0)); endmodule"#,
    );
    let d = &loaded.design.design;
    let mut s = TransitionSystem::from_design(d).unwrap();
    let spec = |p| {
        serde_json::from_value(
            serde_json::json!({"signal":"clk","change_phase":p,"inputs":["data"]}),
        )
        .unwrap()
    };
    for p in [1, 3, 4] {
        assert!(s.schedule_clocks(d, &[spec(p)]).is_err());
    }
    s.schedule_clocks(d, &[spec(0), "other".into()]).unwrap();
    let schedule = s.clock_constraints().1;
    let owner = &s.clock_model.as_ref().unwrap().clocks[0];
    let (a, b) = input(&s, d, "data");
    let f = &mut s.formula;
    let same = f.same_value(a, b);
    let change = f.not(same);
    for phase in 0..4 {
        let bits = f.bits(owner.width(), phase);
        let at = f.eq(owner.current.clone(), bits);
        for advancing in [true, false] {
            let advance = if advancing {
                owner.advance.clone()
            } else {
                f.not(owner.advance.clone())
            };
            status(
                &[schedule.clone(), at.clone(), advance, change.clone()],
                if phase == 0 && advancing {
                    Status::Sat
                } else {
                    Status::Unsat
                },
            );
        }
    }
    // The reset may change even at the forbidden non-toggle data phase.
    let phase = f.bits(owner.width(), 2);
    let at = f.eq(owner.current.clone(), phase);
    let (a, b) = input(&s, d, "rst_n");
    let same = s.formula.same_value(a, b);
    status(&[schedule, at, s.formula.not(same)], Status::Sat);
}

#[test]
fn total_nba_decoder_has_distinct_active_and_settled_values() {
    let rtl = r#"module test(input bit clk, data);
        bit decoded, q;
        always_comb case (data) 0: decoded <= 0; default: decoded <= 1; endcase
        always_ff @(posedge clk) q <= decoded;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#;
    let (_, _, loaded) = load(rtl);
    let d = &loaded.design.design;
    let id = d
        .expressions
        .iter()
        .position(
            |e| matches!(e.kind,vigil::vir::ExprKind::Signal(id) if d.signal(id).name=="decoded"),
        )
        .unwrap();
    let id = vigil::vir::ExprId(id as u32);
    let mut s = TransitionSystem::with_expressions(d, &[id]).unwrap();
    let (clk0, clk1) = input(&s, d, "clk");
    let (data0, data1) = input(&s, d, "data");
    let (_, q1) = update(&s, d, "q");
    let f = &mut s.formula;
    let mut at = vec![
        s.relation.clone(),
        equal(f, clk0, 0),
        equal(f, clk1, 1),
        equal(f, data0, 0),
        equal(f, data1, 1),
    ];
    status(&at, Status::Sat);
    let old = equal(f, q1, 0);
    let active = equal(f, s.expressions[&id].clone(), 0);
    let settled = equal(f, s.post_expressions[&id].clone(), 1);
    let correct = f.and(old, active);
    let correct = f.and(correct, settled);
    at.push(f.not(correct));
    status(&at, Status::Unsat);
    // A decoder feeding an event needs delta-cycle scheduling, not a snapshot.
    let (_, _, bad) = load(&rtl.replace("@(posedge clk) q <=", "@(posedge decoded) q <="));
    assert!(TransitionSystem::from_design(&bad.design.design).is_err());
}

#[test]
fn derived_async_reset_clears_after_the_clock_nba() {
    let (_, _, loaded) = load(
        r#"module test(input bit clk, dst_clk, rst_n);
        bit dst_pulse, q;
        wire effective_rst_n = rst_n && dst_pulse;
        always_ff @(posedge dst_clk) dst_pulse <= 0;
        always_ff @(posedge clk or negedge effective_rst_n) q <= effective_rst_n;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let d = &loaded.design.design;
    let s = TransitionSystem::from_design(d).unwrap();
    let (src0, src1) = input(&s, d, "clk");
    let (dst0, dst1) = input(&s, d, "dst_clk");
    let (rst0, rst1) = input(&s, d, "rst_n");
    let (q0, q1) = update(&s, d, "q");
    let f = &mut Formula::default();
    for (src, dst, old_q, expected) in [(0, 1, 1, 0), (1, 1, 0, 0), (1, 0, 0, 1)] {
        let mut at = vec![
            s.relation.clone(),
            equal(f, src0.clone(), 0),
            equal(f, src1.clone(), src),
            equal(f, dst0.clone(), 0),
            equal(f, dst1.clone(), dst),
            equal(f, rst0.clone(), 1),
            equal(f, rst1.clone(), 1),
            equal(f, update(&s, d, "dst_pulse").0, 1),
            equal(f, q0.clone(), old_q),
        ];
        status(&at, Status::Sat);
        let ok = equal(f, q1.clone(), expected);
        at.push(f.not(ok));
        status(&at, Status::Unsat);
    }
}

#[test]
fn diamond_counts_both_delta_activations_in_one_step() {
    let (_, _, loaded) = load(
        r#"module test(input bit clk);
        bit a, b; bit [1:0] q;
        always_ff @(posedge a or posedge b) q <= q + 1'b1;
        always_ff @(posedge a) b <= 1;
        always_ff @(posedge clk) a <= 1;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let d = &loaded.design.design;
    let s = TransitionSystem::from_design(d).unwrap();
    let (clk0, clk1) = input(&s, d, "clk");
    let f = &mut Formula::default();
    let mut at = vec![s.relation.clone(), equal(f, clk0, 0), equal(f, clk1, 1)];
    for name in ["a", "b", "q"] {
        at.push(equal(f, update(&s, d, name).0, 0));
    }
    status(&at, Status::Sat);
    let id = s
        .updates
        .iter()
        .find(|u| d.signal(u.signal).name == "q")
        .unwrap()
        .signal;
    let event = s
        .events
        .iter()
        .find(|e| e.updates.contains_key(&id))
        .unwrap();
    let count = equal(f, update(&s, d, "q").1, 2);
    let latest = equal(f, event.updates[&id].clone(), 2);
    let ok = f.and(count, latest);
    let ok = f.and(ok, event.guard.clone());
    at.push(f.not(ok));
    status(&at, Status::Unsat);
}

#[test]
fn derived_body_reads_the_settled_input_nba_decoder() {
    let (_, _, loaded) = load(
        r#"module test(input bit clk, data);
        bit a, decoded, q;
        always_comb case (data) 0: decoded <= 0; default: decoded <= 1; endcase
        always_ff @(posedge clk) a <= 1;
        always_ff @(posedge a) q <= decoded;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let d = &loaded.design.design;
    let s = TransitionSystem::from_design(d).unwrap();
    let f = &mut Formula::default();
    let mut at = vec![s.relation.clone(), equal(f, update(&s, d, "a").0, 0)];
    for name in ["clk", "data"] {
        let (old, new) = input(&s, d, name);
        at.extend([equal(f, old, 0), equal(f, new, 1)]);
    }
    status(&at, Status::Sat);
    at.push(equal(f, update(&s, d, "q").1, 0));
    status(&at, Status::Unsat);
}

#[test]
fn derived_cycles_and_unsettled_event_sources_are_rejected() {
    let cycle = "cyclic derived event edge requires an event scheduler";
    let unsettled = "event depends on combinational storage or NBA decoder";
    for (body, reason) in [
        (
            "always_ff @(posedge b) a <= ~a; always_ff @(posedge a) b <= ~b;",
            cycle,
        ),
        ("always_ff @(posedge a) a <= ~a;", cycle),
        ("always_latch if (en) a = data;", unsettled),
        (
            "always_comb case (data) 0: a <= 0; default: a <= 1; endcase",
            unsettled,
        ),
        (
            "always_ff @(posedge clk) begin a <= 1; a <= 0; end",
            "intermediate NBA writes",
        ),
        (
            "always_ff @(posedge clk) a <= en; always_latch if (a) b = data;",
            "intermediate combinational storage",
        ),
        (
            "always_ff @(posedge clk) a <= en; always @* b = a;",
            "intermediate combinational storage",
        ),
        (
            "always_ff @(posedge clk) a <= en; always_comb case (a) 0: b <= 0; default: b <= 1; endcase",
            "still-pending NBA decoder",
        ),
        (
            "always_ff @(posedge clk) a <= en; always @(posedge a) P: assert property (@(posedge a) data);",
            "procedural assertion in derived-edge process",
        ),
        ("always @* a = data;", unsettled),
        (
            "always_ff @(posedge clk) a <= en; always @(posedge a) b = en;",
            "blocking race in derived-edge delta round",
        ),
    ] {
        let (_, _, loaded) = load(&format!(
            "module test(input bit clk, en, data); bit a,b,q;
            {body} always_ff @(posedge (a && en)) q <= b;
            Goal: assert property (@(posedge clk) s_eventually q); endmodule"
        ));
        let error = TransitionSystem::from_design(&loaded.design.design).unwrap_err();
        assert!(error.to_string().contains(reason), "{error}");
    }
}

#[test]
fn disable_iff_cannot_observe_a_derived_delta_write() {
    let (dir, _, _) = load(
        r#"module test(input bit clk, req, ack);
        bit a, q; always_ff @(posedge clk) a <= req; always_ff @(posedge a) q <= ack;
        Goal: assert property (@(posedge clk) disable iff (q) req |-> s_eventually ack); endmodule"#,
    );
    let write = |name, text| std::fs::write(dir.path().join(name), text).unwrap();
    write(
        "vigil.toml",
        r#"version = 1
design = { top = "test", files = ["design.sv"] }
verify = { targets = ["Goal"] }
clock = [{ signal = "clk" }]
"#,
    );
    write(
        "red.json",
        r#"{"histories":[{"name":"wait","initial":false,"update":"!ap1 & ((wait & !cancel0_since) | (ap0 & !cancel0_now))"}],"target":"G F (!wait | cancel0_since | ap1)","assumptions":"True"}"#,
    );
    write("proof.sva", MODEL);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_vigil"))
        .current_dir(dir.path())
        .args([
            "--case",
            "vigil.toml",
            "--check-reduction",
            "red.json",
            "--check-proof",
            "proof.sva",
        ])
        .output()
        .unwrap();
    let message = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success()
            && message
                .contains("disable condition observes derived-edge storage across delta cycles"),
        "{message}"
    );
}

#[test]
fn rate_inputs_publish_at_commit_not_in_the_active_or_preponed_frame() {
    use vigil::symbolic::transition::ClockEdges;
    use vigil::vir::{ExprId, ExprKind};
    let (_, _, loaded) = load(
        r#"module test(input bit clk, obs_clk, input logic d);
        wire pin = d; bit q, capture, delayed; bit [1:0] pair;
        always_ff @(posedge clk) begin q <= !q; capture <= pin; delayed <= $past(pin); end
        always_ff @(posedge obs_clk) pair <= {q,pin};
        Goal: assert property (@(posedge clk) s_eventually pin); endmodule"#,
    );
    let design = &loaded.design.design;
    let pin = ExprId(
        design
            .expressions
            .iter()
            .position(|e| matches!(e.kind, ExprKind::Signal(id) if design.signal(id).name == "pin"))
            .unwrap() as u32,
    );
    for (field, kind) in [
        ("", ClockEdges::Posedge),
        (r#", "rate_edges":"both_edges""#, ClockEdges::BothEdges),
    ] {
        let clocks = [
            format!(r#"{{"signal":"clk","rate_inputs":["d"]{field}}}"#)
                .parse()
                .unwrap(),
            "obs_clk".into(),
        ];
        let mut s = TransitionSystem::with_clocks(
            design,
            &[pin],
            vigil::symbolic::transition::TransitionOptions {
                input_domain: vigil::symbolic::transition::InputDomain::FourState,
                ..Default::default()
            },
            &clocks,
        )
        .unwrap();
        let (_, schedule) = s.clock_constraints();
        let model = s.clock_model.as_ref().unwrap();
        let edge = model.clocks[0].edge_event(&mut s.formula, kind);
        let rise = model.clocks[0].edge_event(&mut s.formula, ClockEdges::Posedge);
        let observe = model.clocks[1].edge_event(&mut s.formula, ClockEdges::Posedge);
        let (d0, d1) = input(&s, design, "d");
        let (q0, q1) = update(&s, design, "q");
        let (_, pair) = update(&s, design, "pair");
        let (_, capture) = update(&s, design, "capture");
        let f = &mut s.formula;
        let same = f.same_value(d0.clone(), d1.clone());
        let changed = f.not(same);
        let step = f.and(schedule, s.relation);
        status(
            &[step.clone(), f.not(edge.clone()), changed.clone()],
            Status::Unsat,
        );
        // Both-edge binding additionally permits changes on a falling edge.
        status(
            &[step.clone(), f.not(rise.clone()), changed],
            if kind == ClockEdges::BothEdges {
                Status::Sat
            } else {
                Status::Unsat
            },
        );
        for (frame, expected) in [
            (&s.pre_expressions, &d0),
            (&s.expressions, &d0),
            (&s.post_expressions, &d1),
        ] {
            assert_eq!(frame[&pin], *expected);
        }
        assert_eq!(s.histories[0].sampled, d0);
        // On coincident edges the observer sees the whole old pair, even
        // though both members change. The linked next boundary is wholly new.
        let mut at_edge = vec![
            step.clone(),
            rise,
            observe.clone(),
            equal(f, d0.clone(), 0),
            equal(f, q0.clone(), 0),
            equal(f, d1.clone(), 1),
        ];
        status(&at_edge, Status::Sat);
        let old_pair = equal(f, pair.clone(), 0);
        let new_ff = equal(f, q1, 1);
        let old_input = equal(f, capture, 0);
        let correct = f.and(old_pair, new_ff);
        let correct = f.and(correct, old_input);
        at_edge.push(f.not(correct));
        status(&at_edge, Status::Unsat);
        // At any intervening observer edge after that commit, before the next
        // driver edge, the newly published pair is what the observer samples.
        let mut later = vec![step, f.not(edge), observe, equal(f, d0, 1), equal(f, q0, 1)];
        status(&later, Status::Sat);
        let new_pair = equal(f, pair, 3);
        later.push(f.not(new_pair));
        status(&later, Status::Unsat);
    }
}

#[test]
fn rate_input_ownership_and_event_cones_fail_closed() {
    use serde_json::json;
    use vigil::symbolic::transition::ClockSpec;
    let (_, _, loaded) = load(
        r#"module test(input bit clk, other, arst, d, en);
        bit q,r; wire derived = en && d;
        always_ff @(posedge clk or posedge arst) q <= !arst;
        always_ff @(posedge derived) r <= q;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let d = &loaded.design.design;
    let rates = |names| json!({"signal":"clk","rate_inputs":names});
    for (config, reason) in [
        (json!([rates(json!(["arst"]))]), "asynchronous event"),
        (json!([rates(json!(["en"]))]), "derived event"),
        (
            json!([rates(json!(["d"])),{"signal":"other","inputs":["d"]}]),
            "distinct from clocks and inputs",
        ),
        (
            json!([rates(json!(["d"])),{"signal":"other","rate_inputs":["d"]}]),
            "duplicate rate_input",
        ),
        (json!([rates(json!(["d", "d"]))]), "duplicate rate_input"),
        (json!([rates(json!(["clk"]))]), "distinct from clocks"),
        (json!([rates(json!(["q"]))]), "not a top-level input"),
        (json!([rates(json!(["missing"]))]), "not a top-level input"),
        (json!([rates(json!([""]))]), "nonempty"),
    ] {
        let clocks: Vec<ClockSpec> = serde_json::from_value(config).unwrap();
        let err = TransitionSystem::with_clocks(d, &[], Default::default(), &clocks).unwrap_err();
        assert!(err.to_string().contains(reason), "{err}");
    }
    let mut raw = TransitionSystem::from_design(d).unwrap();
    let clocks: Vec<_> = serde_json::from_value(json!([rates(json!(["other"]))])).unwrap();
    assert!(
        raw.schedule_clocks(d, &clocks)
            .unwrap_err()
            .to_string()
            .contains("RTL construction")
    );
}

#[test]
fn raw_startup_sequence_links_to_the_first_running_rate_edge() {
    let (_dir, req, _) = load(
        r#"module test(input bit clk,d); bit q;
        always_ff @(posedge clk) q<=d;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let sequence = serde_json::from_value(serde_json::json!({"steps":[
        {"assume":"!clk && !d"},{"assume":"!clk && d"},
        {"assume":"clk"},{"assume":"!clk"}
    ]}))
    .unwrap();
    let (loaded, init) =
        vigil::frontend::lower_with_startup(&req, MODEL, "cert.sva", &sequence).unwrap();
    let design = &loaded.design.design;
    let clocks = [r#"{"signal":"clk","initial_phase":1,"rate_inputs":["d"]}"#
        .parse()
        .unwrap()];
    let mut s =
        TransitionSystem::with_clocks(design, &init.predicates, Default::default(), &clocks)
            .unwrap();
    let start = s
        .initial_state(
            design,
            &InitialOptions {
                sequence: init.predicates,
                sequence_holds: init.holds,
                stable_event_inputs: true,
                ..Default::default()
            },
        )
        .unwrap()
        .predicate;
    let (_, schedule) = s.clock_constraints();
    let (d0, d1) = input(&s, design, "d");
    let (q0, q1) = update(&s, design, "q");
    let f = &mut s.formula;
    let mut step = vec![start, schedule, s.relation, equal(f, d1, 0)];
    status(&step, Status::Sat);
    let expected = [d0, q0, q1]
        .into_iter()
        .map(|x| equal(f, x, 1))
        .collect::<Vec<_>>();
    for value in expected {
        step.push(f.not(value));
        status(&step, Status::Unsat);
        step.pop();
    }
}

#[test]
fn unrelated_async_event_sees_old_rate_data_and_derived_round_sees_commit() {
    let (_, _, loaded) = load(
        r#"module test(input bit clk, other, arst, d);
        bit q, async_read, delta_read;
        always_ff @(posedge clk) q<=1;
        always_ff @(posedge arst) async_read<=d;
        always_ff @(posedge q) delta_read<=d;
        Goal: assert property (@(posedge clk) s_eventually q); endmodule"#,
    );
    let design = &loaded.design.design;
    let clocks = [
        r#"{"signal":"clk","rate_inputs":["d"]}"#.parse().unwrap(),
        r#"{"signal":"other","inputs":["arst"]}"#.parse().unwrap(),
    ];
    let mut s = TransitionSystem::with_clocks(design, &[], Default::default(), &clocks).unwrap();
    let (_, schedule) = s.clock_constraints();
    let (a, b) = input(&s, design, "arst");
    let (c, d) = input(&s, design, "d");
    let (q, _) = update(&s, design, "q");
    let (_, async_read) = update(&s, design, "async_read");
    let (_, delta_read) = update(&s, design, "delta_read");
    let f = &mut s.formula;
    let mut step = vec![
        s.relation,
        schedule,
        equal(f, a, 0),
        equal(f, b, 1),
        equal(f, c, 0),
        equal(f, d, 1),
        equal(f, q, 0),
    ];
    status(&step, Status::Sat);
    let active = equal(f, async_read, 0);
    let committed = equal(f, delta_read, 1);
    let correct = f.and(active, committed);
    step.push(f.not(correct));
    status(&step, Status::Unsat);
}
