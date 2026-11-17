use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
use vigil::initialization::InitialState;
use vigil::liveness::Verdict;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};
use vigil::symbolic::transition::{ClockSpec, TransitionSystem};

fn load(source: &str, proof: &str) -> LoweredModel {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    lower_with_model(
        &CompileRequest {
            source_files: vec![path.display().to_string()],
            top_modules: vec!["dut".into()],
            include_dirs: vec![],
            defines: vec![],
            parameters: vec![],
            allow_hierarchical_const: false,
        },
        proof,
        "proof.sva",
    )
    .unwrap()
}

fn solver() -> Portfolio {
    let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
    config.backends = vec![Backend::Z3];
    Portfolio::new(config).unwrap()
}

fn check(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        assert_eq!(
            Portfolio::new(config)
                .unwrap()
                .check(&Query::new(assertions, &[]).unwrap())
                .unwrap()
                .status,
            expected,
            "{backend:?}"
        );
    }
}

fn specs(value: serde_json::Value) -> Vec<ClockSpec> {
    serde_json::from_value(value).unwrap()
}

const RTL: &str = r#"module dut(input bit a, b, da, db);
    bit qa = 0, qb = 0;
    always_ff @(posedge a) qa <= da;
    always_ff @(posedge b) qb <= db;
    Goal: assert property (@(posedge a) s_eventually qa);
endmodule"#;
const PROOF: &str = r#"(* vig_target="Goal" *) module Proof;
    (* vig_node, vig_initial *) property Any; 1'b1; endproperty
    (* vig_edge, vig_from="Any", vig_to="Any" *) property Loop; 1'b1; endproperty
endmodule"#;

#[test]
fn shared_advances_preserve_period_ratios_and_offsets() {
    let source = RTL.replace("input bit a, b, da, db", "input bit a, b, c, da, db");
    let loaded = load(&source, PROOF);
    let d = &loaded.design.design;
    let clocks = specs(serde_json::json!([
        {"signal":"a", "advance_group":"bus", "period":4, "low_ticks":2, "initial_phase":0},
        {"signal":"b", "advance_group":"bus", "period":6, "low_ticks":3, "initial_phase":1},
        "c"
    ]));
    let mut f = Formula::default();
    let mut frames = Vec::new();
    let mut conditions = Vec::new();
    // Twelve selected ticks with pauses while the independent clock advances.
    let advances = [
        true, true, false, true, true, true, false, true, true, true, true, false, true, true, true,
    ];
    for (index, advance) in advances.into_iter().enumerate() {
        let mut s = TransitionSystem::from_design(d).unwrap();
        s.schedule_clocks(d, &clocks).unwrap();
        conditions.extend([s.relation.clone(), s.clock_constraints().1]);
        let selected = s.clock_model.as_ref().unwrap().clocks[0].advance.clone();
        conditions.push(if advance { selected } else { f.not(selected) });
        if index == 0 {
            conditions.push(s.initial_state(d, &Default::default()).unwrap().predicate);
        }
        if let Some(previous) = frames.last() {
            let previous: &TransitionSystem = previous;
            conditions.push(
                previous
                    .clock_model
                    .as_ref()
                    .unwrap()
                    .link(&mut f, s.clock_model.as_ref().unwrap()),
            );
            for (a, b) in previous.inputs.iter().zip(&s.inputs) {
                conditions.push(f.same_value(a.sampled.clone(), b.before.clone()));
            }
            for (a, b) in previous.updates.iter().zip(&s.updates) {
                conditions.push(f.same_value(a.after.clone(), b.before.clone()));
            }
        }
        frames.push(s);
    }
    check(&conditions, Status::Sat);
    // At step 1 both clocks rise: a 1->2, b 2->3. Pauses delay both:
    // a next rises at global step 7, b at 9, preserving the tick ratio.
    for (index, name, toggles) in [
        (1, "a", true),
        (1, "b", true),
        (7, "a", true),
        (7, "b", false),
        (9, "b", true),
        (2, "a", false),
        (2, "b", false),
    ] {
        let s = &frames[index];
        let clock = s
            .clock_model
            .as_ref()
            .unwrap()
            .clocks
            .iter()
            .find(|c| c.config.signal == name)
            .unwrap();
        let event = clock.toggles(&mut f);
        let violation = if toggles { f.not(event) } else { event };
        let mut query = conditions.clone();
        query.push(violation);
        check(&query, Status::Unsat);
    }
}

#[test]
fn independent_advances_allow_stalls_and_domain_local_input_changes() {
    let loaded = load(RTL, PROOF);
    let d = &loaded.design.design;
    let mut s = TransitionSystem::from_design(d).unwrap();
    s.schedule_clocks(
        d,
        &specs(serde_json::json!([
            {"signal":"a", "inputs":["da"]}, {"signal":"b", "inputs":["db"]}
        ])),
    )
    .unwrap();
    let schedule = s.clock_constraints().1;
    let model = s.clock_model.as_ref().unwrap();
    let a = model.clocks[0].clone();
    let b = model.clocks[1].clone();
    let f = &mut s.formula;
    let one = f.bits(2, 1);
    let pa = f.eq(a.current.clone(), one.clone());
    let pb = f.eq(b.current.clone(), one);
    let base = vec![s.relation.clone(), schedule, pa, pb];
    for (aa, bb) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut query = base.clone();
        query.push(if aa {
            a.advance.clone()
        } else {
            f.not(a.advance.clone())
        });
        query.push(if bb {
            b.advance.clone()
        } else {
            f.not(b.advance.clone())
        });
        check(&query, if aa || bb { Status::Sat } else { Status::Unsat });
    }
    for (name, expected) in [("da", Status::Unsat), ("db", Status::Sat)] {
        let input = s
            .inputs
            .iter()
            .find(|i| d.signal(i.signal).name == name)
            .unwrap();
        let equal = f.same_value(input.before.clone(), input.sampled.clone());
        let mut query = base.clone();
        query.extend([a.advance.clone(), f.not(b.advance.clone()), f.not(equal)]);
        check(&query, expected);
    }
}

#[test]
fn shared_groups_correlate_only_their_members_and_allow_joint_stalls() {
    let source = RTL.replace("input bit a, b, da, db", "input bit a, b, c, da, db");
    let loaded = load(&source, PROOF);
    let d = &loaded.design.design;
    let mut s = TransitionSystem::from_design(d).unwrap();
    s.schedule_clocks(
        d,
        &specs(serde_json::json!([
            {"signal":"a", "advance_group":"bus", "period":4, "low_ticks":2},
            {"signal":"b", "advance_group":"bus", "period":6, "low_ticks":3, "progress":true},
            {"signal":"c", "advance_group":"other", "period":4, "low_ticks":2}
        ])),
    )
    .unwrap();
    let base = vec![s.relation.clone(), s.clock_constraints().1];
    let clocks = s.clock_model.as_ref().unwrap().clocks.clone();
    assert!(s.clock_progresses(clocks[0].signal));
    assert!(s.clock_progresses(clocks[1].signal));
    assert!(!s.clock_progresses(clocks[2].signal));
    let f = &mut s.formula;
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                let mut query = base.clone();
                for (clock, advance) in clocks.iter().zip([a, b, c]) {
                    query.push(if advance {
                        clock.advance.clone()
                    } else {
                        f.not(clock.advance.clone())
                    });
                }
                check(
                    &query,
                    if a == b && (a || c) {
                        Status::Sat
                    } else {
                        Status::Unsat
                    },
                );
                if !a && !b {
                    for clock in &clocks[..2] {
                        let same = f.eq(clock.current.clone(), clock.next.clone());
                        let mut violation = query.clone();
                        violation.push(f.not(same));
                        check(&violation, Status::Unsat);
                    }
                }
            }
        }
    }
}

#[test]
fn single_clock_advances_from_every_legal_initial_phase() {
    let loaded = load(RTL, PROOF);
    let d = &loaded.design.design;
    for spec in [serde_json::json!("a"), serde_json::json!({"signal":"a"})] {
        let mut s = TransitionSystem::from_design(d).unwrap();
        s.schedule_clocks(d, &specs(serde_json::json!([spec])))
            .unwrap();
        let base = vec![
            s.relation.clone(),
            s.clock_constraints().1,
            s.initial_state(d, &Default::default()).unwrap().predicate,
        ];
        let clock = s.clock_model.as_ref().unwrap().clocks[0].clone();
        assert!(s.clock_progresses(clock.signal));
        for phase in 0..4 {
            let f = &mut s.formula;
            let phase = f.bits(2, phase);
            let at_phase = f.eq(clock.current.clone(), phase);
            let mut moving = base.clone();
            moving.push(at_phase);
            check(&moving, Status::Sat);
            let mut stalled = moving.clone();
            stalled.push(f.not(clock.advance.clone()));
            check(&stalled, Status::Unsat);
            let holds = f.eq(clock.current.clone(), clock.next.clone());
            moving.push(holds);
            check(&moving, Status::Unsat);
        }
    }
}

#[test]
fn global_ranking_accepts_unbounded_interleaving_but_not_silent_clock_fairness() {
    let loaded = load(
        r#"module dut(input bit a, b);
        bit [1:0] q = 2;
        bit other = 0;
        always_ff @(posedge a) if(q != 0) q <= q - 1'b1;
        always_ff @(posedge b) other <= ~other;
        Goal: assert property (@(posedge a) s_eventually (q == 0));
    endmodule"#,
        r#"(* vig_target="Goal" *) module Proof;
        (* vig_node, vig_initial *) property Any; 1'b1; endproperty
        (* vig_edge, vig_from="Any", vig_to="Any" *) property Loop; 1'b1; endproperty
        (* vig_rank, vig_region="Any" *) property Rank; q; endproperty
    endmodule"#,
    );
    for progress in [false, true] {
        let clocks = specs(serde_json::json!([
            {"signal":"a", "progress":progress}, "b"
        ]));
        let result = vigil::liveness::verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Auto,
            &clocks,
            Default::default(),
            &solver(),
        );
        if progress {
            let report = result.unwrap();
            assert_eq!(report.verdict, Verdict::Proven, "{report:?}");
        } else {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("progress of the target clock")
            );
        }
    }
}

#[test]
fn shared_clock_group_uses_global_checks_and_rejects_a_false_rank() {
    for broken in [false, true] {
        let loaded = load(
            &format!(
                r#"module dut(input bit a, b);
            bit [1:0] q = 2;
            bit other;
            always_ff @(posedge a) if(q != 0) q <= {};
            always_ff @(posedge b) other <= ~other;
            Goal: assert property (@(posedge a) s_eventually (q == 0));
        endmodule"#,
                if broken { "q" } else { "q - 1'b1" }
            ),
            r#"(* vig_target="Goal" *) module Proof;
            (* vig_node, vig_initial *) property Any; 1'b1; endproperty
            (* vig_edge, vig_from="Any", vig_to="Any" *) property Loop; 1'b1; endproperty
            (* vig_rank, vig_region="Any" *) property Rank; q; endproperty
        endmodule"#,
        );
        let clocks = specs(serde_json::json!([
            {"signal":"a", "advance_group":"bus", "period":4, "low_ticks":2},
            {"signal":"b", "advance_group":"bus", "period":7, "low_ticks":3}
        ]));
        let report = vigil::liveness::verify(
            &loaded.design.design,
            &loaded.graph,
            InitialState::Auto,
            &clocks,
            Default::default(),
            &solver(),
        )
        .unwrap();
        assert_eq!(
            report.verdict,
            if broken {
                Verdict::CertificateRejected
            } else {
                Verdict::Proven
            },
            "{report:?}"
        );
    }
}

#[test]
fn histories_update_only_on_their_own_sampling_event() {
    let source = RTL.replace(
        "Goal:",
        "StableA: assume property (@(posedge a) $stable(da));\nGoal:",
    );
    let loaded = load(&source, PROOF);
    let d = &loaded.design.design;
    let mut s = TransitionSystem::with_expressions(d, &loaded.graph.state_expressions()).unwrap();
    s.schedule_clocks(d, &["a".into(), "b".into()]).unwrap();
    let schedule = s.clock_constraints().1;
    let clocks = s.clock_model.as_ref().unwrap().clocks.clone();
    let history = s.histories[0].clone();
    let data = s
        .inputs
        .iter()
        .find(|i| d.signal(i.signal).name == "da")
        .unwrap()
        .before
        .clone();
    let f = &mut s.formula;
    let zero = f.logic_known(1, 0, false);
    let one = f.logic_known(1, 1, false);
    let old = f.same_value(history.before, zero.clone());
    let sampled = f.same_value(data, one.clone());
    let phase = f.bits(2, 1);
    let pa = f.eq(clocks[0].current.clone(), phase.clone());
    let pb = f.eq(clocks[1].current.clone(), phase);
    for advances in [false, true] {
        let mut assertions = vec![
            s.relation.clone(),
            schedule.clone(),
            old.clone(),
            sampled.clone(),
            pa.clone(),
            pb.clone(),
            clocks[1].advance.clone(),
        ];
        assertions.push(if advances {
            clocks[0].advance.clone()
        } else {
            f.not(clocks[0].advance.clone())
        });
        check(&assertions, Status::Sat);
        let expected = if advances { one.clone() } else { zero.clone() };
        let correct = f.same_value(history.after.clone(), expected);
        assertions.push(f.not(correct));
        check(&assertions, Status::Unsat);
    }
}
