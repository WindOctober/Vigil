use vigil::ffi::CompileRequest;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::logic::Logic;
use vigil::symbolic::transition::{ClockSpec, InitialOptions, TransitionSystem};
use vigil::verification::step::PreparedStep;
use vigil::vir::{Design, EdgeKind, SignalId};

const SOURCE: &str = r#"module dut(input bit clk, other, input logic [1:0] data);
    bit [2:0] q = 2;
    bit falling = 0;
    bit remote = 0;
    always @(posedge clk) q <= q + data;
    always @(negedge clk) falling <= !falling;
    always @(posedge other) remote <= !remote;
endmodule"#;

fn load(
    source: &str,
    clocks: &[ClockSpec],
) -> (
    vigil::frontend::LoweredModel,
    TransitionSystem,
    PreparedStep,
) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("design.sv");
    std::fs::write(&path, source).unwrap();
    let request = CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["dut".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
        allow_hierarchical_const: false,
    };
    let model = vigil::frontend::lower_with_model(
        &request,
        r#"module Proof;
        (* vig_node, vig_initial *) property Goal; q == 3; endproperty
        (* vig_node *) property Data; data == 1; endproperty
    endmodule"#,
        "proof.sva",
    )
    .unwrap();
    let design = &model.design.design;
    let mut raw =
        TransitionSystem::with_expressions(design, &model.graph.state_expressions()).unwrap();
    raw.schedule_clocks(design, clocks).unwrap();
    let initial = raw
        .initial_state(design, &InitialOptions::default())
        .unwrap()
        .predicate;
    let step = PreparedStep::new(design, model.graph.contract(), &raw, initial).unwrap();
    (model, raw, step)
}

fn id(d: &Design, name: &str) -> SignalId {
    d.signals().iter().find(|s| s.name == name).unwrap().id
}

fn input(s: &TransitionSystem, d: &Design, name: &str) -> (Logic, Logic) {
    let i = s.inputs.iter().find(|i| i.signal == id(d, name)).unwrap();
    (i.before.clone(), i.sampled.clone())
}

fn stored(s: &TransitionSystem, d: &Design, name: &str) -> (Logic, Logic) {
    let u = s.updates.iter().find(|u| u.signal == id(d, name)).unwrap();
    (u.before.clone(), u.after.clone())
}

fn eq(s: &mut TransitionSystem, value: Logic, n: u64) -> BoolTerm {
    let constant = s.formula.logic_known(value.width(), n, value.signed());
    s.formula.same_value(value, constant)
}

fn check(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let answer = Portfolio::new(config)
            .unwrap()
            .check(&Query::new(assertions, &[]).unwrap())
            .unwrap();
        assert_eq!(answer.status, expected, "{backend:?}");
    }
}

#[test]
fn sampling_reads_pre_state_and_holds_data_while_rtl_updates() {
    let (m, _, mut step) = load(SOURCE, &["clk".into(), "other".into()]);
    let d = &m.design.design;
    let event = step
        .sampling_event(id(d, "clk"), EdgeKind::PosEdge)
        .unwrap();
    let s = &mut step.system;
    let (data, execution) = input(s, d, "data");
    let (_, after) = stored(s, d, "q");
    let pre_goal = s.pre_expressions[&m.graph.nodes()[0].predicate].clone();
    let post_goal = s.post_expressions[&m.graph.nodes()[0].predicate].clone();
    let mut premises = vec![
        s.relation.clone(),
        step.initial,
        event,
        eq(s, data.clone(), 1),
    ];
    check(&premises, Status::Sat);
    let before = s.formula.is_true(pre_goal);
    let after_goal = s.formula.is_true(post_goal);
    let no_early_sample = s.formula.not(before);
    let correct = s.formula.and(no_early_sample, after_goal);
    let updated = eq(s, after, 3);
    let held = s.formula.same_value(data, execution);
    let correct = s.formula.and(correct, updated);
    let correct = s.formula.and(correct, held);
    premises.push(s.formula.not(correct));
    check(&premises, Status::Unsat);
}

#[test]
fn non_sampling_steps_keep_falling_edges_and_free_input_choices() {
    let (m, _, mut step) = load(SOURCE, &["clk".into(), "other".into()]);
    let d = &m.design.design;
    let rise = step
        .sampling_event(id(d, "clk"), EdgeKind::PosEdge)
        .unwrap();
    let fall = step
        .sampling_event(id(d, "clk"), EdgeKind::NegEdge)
        .unwrap();
    let s = &mut step.system;
    let (before, after) = stored(s, d, "falling");
    let mut falling = vec![s.relation.clone(), fall, eq(s, before, 0)];
    check(&falling, Status::Sat);
    let changed = eq(s, after, 1);
    let idle = s.formula.not(rise);
    let correct = s.formula.and(changed, idle);
    falling.push(s.formula.not(correct));
    check(&falling, Status::Unsat);
    let (data, next) = input(s, d, "data");
    let clocks = s.clock_model.as_ref().unwrap().clocks.clone();
    let mut preparation = vec![s.relation.clone(), eq(s, data, 0), eq(s, next, 3)];
    for clock in &clocks {
        let zero = s.formula.bits(clock.width(), 0);
        preparation.push(s.formula.eq(clock.current.clone(), zero));
    }
    check(&preparation, Status::Sat);
    let (q, next_q) = stored(s, d, "q");
    let held = s.formula.same_value(q, next_q);
    preparation.push(s.formula.not(held));
    check(&preparation, Status::Unsat);
}

#[test]
fn independent_clocks_retain_remote_execution_without_target_sampling() {
    let (m, _, mut step) = load(SOURCE, &["clk".into(), "other".into()]);
    let d = &m.design.design;
    let target = step
        .sampling_event(id(d, "clk"), EdgeKind::PosEdge)
        .unwrap();
    let remote = step
        .sampling_event(id(d, "other"), EdgeKind::PosEdge)
        .unwrap();
    assert!(!step.system.clock_progresses(id(d, "clk")));
    let s = &mut step.system;
    let clock = s
        .clock_model
        .as_ref()
        .unwrap()
        .clock(id(d, "clk"))
        .unwrap()
        .clone();
    let (before, after) = stored(s, d, "remote");
    let stalled = s.formula.not(clock.advance);
    let mut premises = vec![s.relation.clone(), remote, stalled, eq(s, before, 0)];
    check(&premises, Status::Sat);
    let no_sample = s.formula.not(target);
    let updated = eq(s, after, 1);
    let correct = s.formula.and(no_sample, updated);
    premises.push(s.formula.not(correct));
    check(&premises, Status::Unsat);
}

#[test]
fn sampled_premises_and_history_are_preserved_by_substitution() {
    let source = SOURCE.replace(
        "endmodule",
        r#"
        Ready: assume property (@(posedge clk) data == 1);
        Stable: assume property (@(posedge clk) $stable(data));
        endmodule"#,
    );
    let (m, _, mut step) = load(&source, &["clk".into(), "other".into()]);
    let d = &m.design.design;
    let event = step
        .sampling_event(id(d, "clk"), EdgeKind::PosEdge)
        .unwrap();
    let s = &mut step.system;
    let (data, _) = input(s, d, "data");
    let history = s.histories[0].clone();
    let mut premises = vec![s.relation.clone(), event.clone()];
    check(&premises, Status::Sat);
    let known = eq(s, data, 1);
    let old = eq(s, history.before.clone(), 1);
    let next = eq(s, history.after.clone(), 1);
    let correct = s.formula.and(known, old);
    let correct = s.formula.and(correct, next);
    premises.push(s.formula.not(correct));
    check(&premises, Status::Unsat);
    let mut idle = vec![s.relation.clone(), s.formula.not(event)];
    check(&idle, Status::Sat);
    let same = s.formula.same_value(history.before, history.after);
    idle.push(s.formula.not(same));
    check(&idle, Status::Unsat);
}

#[test]
fn prepared_gap_is_a_boundary_expression_not_a_fresh_choice() {
    let child = serde_json::from_value(serde_json::json!({"signal":"other", "interval":
        {"reference":"clk","min_edges":1,"max_edges":2,"initial_gap":1}}))
    .unwrap();
    let (m, raw, mut step) = load(SOURCE, &[child, "clk".into()]);
    let event = step
        .sampling_event(id(&m.design.design, "clk"), EdgeKind::PosEdge)
        .unwrap();
    let model = step.system.clock_model.as_ref().unwrap();
    let child = &model.clocks[0];
    let gap = child.gap.as_ref().unwrap();
    assert_ne!(
        raw.clock_model.unwrap().clocks[0]
            .gap
            .as_ref()
            .unwrap()
            .next,
        gap.next
    );
    assert!(
        model
            .state_pairs()
            .contains(&(gap.current.clone(), gap.next.clone()))
    );
    let f = &mut step.system.formula;
    let mut q = vec![
        step.initial,
        step.system.relation.clone(),
        event,
        f.not(child.advance.clone()),
    ];
    check(&q, Status::Sat);
    let two = f.bits(2, 2);
    let expected = f.eq(gap.next.clone(), two);
    q.push(f.not(expected));
    check(&q, Status::Unsat);
}
