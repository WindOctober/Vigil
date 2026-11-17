use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
use vigil::initialization::InitialState;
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
fn single_time_base_progress_reaches_the_checker_without_an_extra_premise() {
    for edge in ["posedge", "negedge"] {
        let (dir, request, loaded) = load(&format!(
            r#"module test(input logic clk);
            bit [1:0] q = 0;
            always_ff @({edge} clk) q <= q + 1'b1;
            Goal: assert property (@({edge} clk) s_eventually (q == 0));
        endmodule"#
        ));
        assert!(loaded.graph.contract().clock_progress.is_none());
        for backend in Backend::ALL {
            let report = vigil::liveness::verify(
                &loaded.design.design,
                &loaded.graph,
                InitialState::Auto,
                &["clk".into()],
                Default::default(),
                &solver(backend),
            )
            .unwrap();
            assert_eq!(
                report.verdict,
                vigil::liveness::Verdict::Proven,
                "{report:?}"
            );
        }
        let error = vigil::liveness::prepare(
            &loaded.design.design,
            &loaded.graph,
            &[],
            Default::default(),
        )
        .unwrap_err();
        assert!(error.to_string().contains("specify the clock"));
        let mut raw = TransitionSystem::with_expressions(
            &loaded.design.design,
            &loaded.graph.state_expressions(),
        )
        .unwrap();
        let initial = raw.declaration_initial.clone();
        let error = vigil::liveness::verify_progress(
            &loaded.design.design,
            &loaded.graph,
            &mut raw,
            initial,
            &solver(Backend::Z3),
        )
        .unwrap_err();
        assert!(error.to_string().contains("configured clock"));
        // The fixed host problem and diagnostic context use the same policy.
        let problem = vigil::verification::task::Task::new(
            request.clone(),
            "Goal".into(),
            InitialState::Auto,
            vec!["clk".into()],
            Default::default(),
        )
        .unwrap();
        let context = dir.path().join("context");
        vigil::workspace::write_context(&problem, &context).unwrap();
        assert!(
            std::fs::read_to_string(context.join("obligation.txt"))
                .unwrap()
                .contains("progress: false")
        );
        let feedback = serde_json::to_value(problem.check(MODEL, &solver(Backend::Z3))).unwrap();
        assert_eq!(feedback["verdict"], "Proven");
        assert_eq!(
            feedback["conditional_on"]["clocking"]["clocks"][0]["progress"],
            false
        );
        if edge == "posedge" {
            let certificate = dir.path().join("proof.sva");
            std::fs::write(&certificate, MODEL).unwrap();
            let config_path = dir.path().join("case.json");
            let mut config = serde_json::json!({
                "top":"test", "files":["design.sv"], "targets":["Goal"]
            });
            for clock in ["clk", "missing"] {
                config["clocks"] = serde_json::json!([clock]);
                std::fs::write(&config_path, config.to_string()).unwrap();
                let output = std::process::Command::new(env!("CARGO_BIN_EXE_vigil"))
                    .arg("--case")
                    .arg(&config_path)
                    .arg("--certificate")
                    .arg(&certificate)
                    .output()
                    .unwrap();
                if clock == "clk" {
                    assert!(
                        output.status.success(),
                        "{}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    let result: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
                    assert_eq!(result["verdict"], "Proven");
                } else {
                    assert!(!output.status.success());
                    assert!(String::from_utf8_lossy(&output.stderr).contains("input not found"));
                }
            }
        }
    }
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
    let mut s = vigil::liveness::prepare(
        d,
        &loaded.graph,
        &["clk".into(), "other".into()],
        Default::default(),
    )
    .unwrap();
    // Source fairness on clk must not authorize scheduling the unrelated input.
    let error = vigil::liveness::prepare(d, &loaded.graph, &["other".into()], Default::default())
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("target sampling clock must be configured")
    );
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
        let error =
            vigil::liveness::prepare(d, &loaded.graph, &names, Default::default()).unwrap_err();
        assert!(error.to_string().contains(message), "{error}");
    }
    let report = vigil::liveness::verify(
        d,
        &loaded.graph,
        InitialState::Auto,
        &[serde_json::from_value(serde_json::json!({"signal":"tick","progress":true})).unwrap()],
        Default::default(),
        &solver(Backend::Z3),
    )
    .unwrap();
    assert_eq!(report.verdict, vigil::liveness::Verdict::Proven);
}
