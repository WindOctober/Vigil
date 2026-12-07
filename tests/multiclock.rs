use serde_json::{Value, json};
use vigil::ffi::CompileRequest;
use vigil::frontend::{LoweredModel, lower_with_model};
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::{BoolTerm, Formula, Sort, Term};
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

fn triple() -> LoweredModel {
    load(
        &RTL.replace("input bit a, b, da, db", "input bit a, b, c, da, db"),
        PROOF,
    )
}

fn child(name: &str, reference: &str, min: u32, max: u32) -> Value {
    json!({"signal":name,"initial_phase":0,"change_phase":0,
        "interval":{"reference":reference,"min_edges":min,"max_edges":max,"initial_gap":0}})
}

fn equals(f: &mut Formula, term: &Term, value: u32) -> BoolTerm {
    let Sort::Bits(width) = term.sort() else {
        panic!("expected bits")
    };
    let value = f.bits(width, value.into());
    f.eq(term.clone(), value)
}

// Unroll independent frames; check every boundary against a concrete trace.
// Do not pin gap/phase values after initialization: link must propagate them.
fn trace(configs: Value, masks: &[u8]) {
    let loaded = triple();
    let d = &loaded.design.design;
    let specs = specs(configs);
    let mut previous = None;
    let mut phases = [0; 3];
    let mut gaps = [0; 3];
    let mut query = Vec::new();
    let mut f = Formula::default();
    let mut correct = f.boolean(true);
    for &mask in masks {
        let mut s = TransitionSystem::from_design(d).unwrap();
        s.schedule_clocks(d, &specs).unwrap();
        query.push(s.clock_constraints().1);
        if previous.is_none() {
            query.push(s.initial_state(d, &Default::default()).unwrap().predicate);
        }
        let model = s.clock_model.unwrap();
        if let Some(prev) = previous.take() {
            let prev: vigil::symbolic::transition::ClockModel = prev;
            query.push(prev.link(&mut f, &model));
        }
        let ref_edge = mask & 1 != 0 && phases[0] % 2 == 1;
        for (i, c) in model.clocks.iter().enumerate() {
            let advance = mask & (1 << i) != 0;
            query.push(if advance {
                c.advance.clone()
            } else {
                f.not(c.advance.clone())
            });
            assert_eq!(c.current.sort(), Sort::Bits(2));
            if let Some(g) = &c.gap {
                let max = c.config.interval.as_ref().unwrap().max_edges;
                assert_eq!(g.current.sort(), Sort::Bits(32 - max.leading_zeros()));
                gaps[i] += u32::from(ref_edge);
                if advance && phases[i] % 2 == 1 {
                    gaps[i] = 0;
                }
                let expected = equals(&mut f, &g.next, gaps[i]);
                correct = f.and(correct, expected);
            }
            phases[i] = (phases[i] + u32::from(advance)) % 4;
            let expected = equals(&mut f, &c.next, phases[i]);
            correct = f.and(correct, expected);
        }
        previous = Some(model);
    }
    check(&query, Status::Sat);
    query.push(f.not(correct));
    check(&query, Status::Unsat);
}

#[test]
fn exact_ratio_allows_joint_or_delayed_edges_and_unrelated_progress() {
    // First child edge coincides with the second ref edge; next child edge
    // follows the fourth ref edge. c advances alone during the pauses.
    trace(
        json!([{"signal":"a","initial_phase":0},child("b","a",2,2),
        {"signal":"c","initial_phase":0}]),
        &[3, 1, 4, 1, 3, 3, 1, 1, 1, 4, 2],
    );
}

#[test]
fn sibling_ratios_have_independent_gaps_and_short_phases() {
    let mut masks = vec![];
    for edge in 1..=15 {
        let mask = 1 | if edge % 3 == 0 { 2 } else { 0 } | if edge % 5 == 0 { 4 } else { 0 };
        masks.extend([mask, mask]);
    }
    trace(
        json!([{"signal":"a","initial_phase":0},child("b","a",3,3),child("c","a",5,5)]),
        &masks,
    );
}

#[test]
fn jitter_can_vary_from_one_to_three_to_ten() {
    let mut masks = vec![];
    for n in [1, 3, 10] {
        masks.extend(std::iter::repeat_n(1, 2 * n));
        // At max, b can prepare on phase 0 and then toggle without a ref edge.
        masks.extend([2, 2]);
    }
    trace(
        json!([{"signal":"a","initial_phase":0},child("b","a",1,10)]),
        &masks,
    );
}

#[test]
fn edge_selectors_and_bounds_are_enforced_before_reset() {
    let loaded = triple();
    let d = &loaded.design.design;
    // Both clocks advance. None means the chosen source and edges are illegal.
    for (min, max, ref_edges, child_edges, gap, pa, pb, next) in [
        (2, 2, "both_edges", "both_edges", 0, 1, 1, None),
        (2, 2, "both_edges", "both_edges", 2, 1, 1, None),
        (1, 10, "both_edges", "both_edges", 0, 0, 3, None),
        (1, 10, "both_edges", "both_edges", 10, 1, 0, None),
        (1, 10, "both_edges", "both_edges", 10, 0, 0, Some(10)),
        (1, 10, "both_edges", "both_edges", 10, 0, 1, Some(0)),
        (3, 3, "both_edges", "both_edges", 3, 3, 0, None), // carry out of an all-ones count
        (2, 2, "posedge", "posedge", 1, 3, 1, None),
        (2, 2, "posedge", "posedge", 1, 1, 3, Some(2)),
        (2, 2, "posedge", "posedge", 2, 3, 3, Some(2)),
        (2, 2, "posedge", "posedge", 1, 1, 1, Some(0)),
        (
            1,
            u32::MAX - 1,
            "both_edges",
            "both_edges",
            u32::MAX - 1,
            3,
            1,
            None,
        ),
        (2, 2, "both_edges", "posedge", 1, 3, 3, Some(2)),
        (2, 2, "posedge", "both_edges", 1, 3, 3, None),
    ] {
        let mut b = child("b", "a", min, max);
        b["interval"]["child_edges"] = json!(child_edges);
        b["interval"]["reference_edges"] = json!(ref_edges);
        let mut s = TransitionSystem::from_design(d).unwrap();
        s.schedule_clocks(d, &specs(json!([b, "a"]))).unwrap(); // forward reference
        let relation = s.clock_constraints().1;
        let model = s.clock_model.unwrap();
        let (b, a) = (&model.clocks[0], &model.clocks[1]);
        let g = b.gap.as_ref().unwrap();
        let f = &mut s.formula;
        let mut q = vec![
            relation,
            a.advance.clone(),
            b.advance.clone(),
            equals(f, &a.current, pa),
            equals(f, &b.current, pb),
            equals(f, &g.current, gap),
        ];
        if let Some(n) = next {
            check(&q, Status::Sat);
            let expected = equals(f, &g.next, n);
            q.push(f.not(expected));
        }
        check(&q, Status::Unsat);
    }
}

#[test]
fn unspecified_initial_gap_ranges_over_the_legal_domain() {
    let loaded = triple();
    let d = &loaded.design.design;
    let mut s = TransitionSystem::from_design(d).unwrap();
    s.schedule_clocks(
        d,
        &specs(json!(["a", {"signal":"b","interval":
        {"reference":"a","min_edges":3,"max_edges":5}}])),
    )
    .unwrap();
    let domain = s.clock_constraints().0;
    let init = s.initial_state(d, &Default::default()).unwrap().predicate;
    let gap = &s.clock_model.as_ref().unwrap().clocks[1]
        .gap
        .as_ref()
        .unwrap()
        .current;
    for n in 0..8 {
        let at = equals(&mut s.formula, gap, n);
        check(
            &[init.clone(), at.clone()],
            if n <= 5 { Status::Sat } else { Status::Unsat },
        );
        if n > 5 {
            check(&[domain.clone(), at], Status::Unsat);
        }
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
fn progress_is_bidirectional_and_transitive_within_components() {
    let loaded = triple();
    let d = &loaded.design.design;
    for separate in [false, true] {
        for fair in [None, Some("c"), Some("a")] {
            let mut configs = vec![
                child("c", "b", 1, 2),
                child("b", "a", 3, 3),
                json!({"signal":"a"}),
            ];
            for c in &mut configs {
                c["progress"] = json!(c["signal"].as_str() == fair);
            }
            if separate {
                configs.push(json!("da"));
            }
            let mut s = TransitionSystem::from_design(d).unwrap();
            s.schedule_clocks(d, &specs(json!(configs))).unwrap();
            let model = s.clock_model.as_ref().unwrap();
            assert_eq!(
                model.progress_representatives().count(),
                usize::from(!separate || fair.is_some())
            );
            for c in &model.clocks {
                assert_eq!(
                    s.clock_progresses(c.signal),
                    !separate || (fair.is_some() && c.config.signal != "da")
                );
            }
        }
    }
}

#[test]
fn invalid_clock_contracts_fail_closed() {
    let loaded = triple();
    let d = &loaded.design.design;
    let mut invalid = vec![
        json!([""]),
        json!(["a", "a"]),
        json!(["qa"]),
        json!([child("a", "missing", 1, 2)]),
        json!([child("a", "", 1, 2)]),
        json!([child("a", "a", 1, 2)]),
        json!([child("a", "b", 1, 2), child("b", "a", 1, 2)]),
        json!([
            child("a", "b", 1, 2),
            child("b", "c", 1, 2),
            child("c", "a", 1, 2)
        ]),
        json!(["a", child("b", "a", 0, 2)]),
        json!(["a", child("b", "a", 3, 2)]),
        json!(["a", child("b", "a", 1, u32::MAX)]),
        json!([{"signal":"a","initial_phase":4}]),
    ];
    let mut b = child("b", "a", 1, 2);
    b["interval"]["initial_gap"] = json!(3);
    invalid.push(json!(["a", b]));
    for p in [1, 3, 4] {
        invalid.push(json!([{"signal":"a","change_phase":p}]));
    }
    for config in invalid {
        let mut s = TransitionSystem::from_design(d).unwrap();
        assert!(
            s.schedule_clocks(d, &specs(config.clone())).is_err(),
            "{config}"
        );
        assert!(s.clock_model.is_none());
    }
    for (field, value) in [
        ("period", json!(6)),
        ("low_ticks", json!(2)),
        ("advance_group", json!("bus")),
    ] {
        assert!(serde_json::from_value::<ClockSpec>(json!({"signal":"a",field:value})).is_err());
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
