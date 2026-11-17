use vigil::ffi::CompileRequest;
use vigil::solver::{Backend, Config, Portfolio, Query, Status};
use vigil::symbolic::formula::BoolTerm;
use vigil::symbolic::transition::{
    InitialOptions, InputDomain, TransitionOptions, TransitionSystem,
};
use vigil::verification::region::{Region, uncancelled};
use vigil::verification::step::PreparedStep;
use vigil::vir::EdgeKind;

const RTL: &str = r#"module dut(input bit clk, input logic request, done, rst_n);
    bit pending = 0;
    wire disabled = !rst_n;
    always @(posedge clk)
        if (!rst_n) pending <= 0;
        else if (done) pending <= 0;
        else if (request) pending <= 1;
endmodule"#;

struct Case {
    model: vigil::frontend::LoweredModel,
    step: PreparedStep,
    event: BoolTerm,
}

impl Case {
    fn load(source: &str) -> Self {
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
            (* vig_node, vig_initial *) property Request; request; endproperty
            (* vig_node *) property Done; done; endproperty
            (* vig_node *) property Pending; pending; endproperty
            (* vig_node *) property Disabled; disabled; endproperty
            (* vig_node *) property Never; 1'b0; endproperty
        endmodule"#,
            "proof.sva",
        )
        .unwrap();
        let d = &model.design.design;
        let mut raw = TransitionSystem::with_options(
            d,
            &model.graph.state_expressions(),
            TransitionOptions {
                input_domain: InputDomain::FourState,
                ..Default::default()
            },
        )
        .unwrap();
        raw.schedule_clocks(d, &["clk".into()]).unwrap();
        let initial = raw
            .initial_state(d, &InitialOptions::default())
            .unwrap()
            .predicate;
        let clock = d.signals().iter().find(|s| s.name == "clk").unwrap().id;
        let mut step = PreparedStep::new(d, model.graph.contract(), &raw, initial).unwrap();
        let event = step.sampling_event(clock, EdgeKind::PosEdge).unwrap();
        Self { model, step, event }
    }

    fn holds(&mut self, name: &str, after: bool) -> BoolTerm {
        let id = self
            .model
            .graph
            .nodes()
            .iter()
            .find(|n| n.name == name)
            .unwrap()
            .predicate;
        let s = &mut self.step.system;
        let frame = if after {
            &s.post_expressions
        } else {
            &s.pre_expressions
        };
        s.formula.is_true(frame[&id].clone())
    }

    fn input(&mut self, name: &str, after: bool, value: char) -> BoolTerm {
        let s = &mut self.step.system;
        let input = s
            .inputs
            .iter()
            .find(|i| self.model.design.design.signal(i.signal).name == name)
            .unwrap();
        let actual = if after {
            input.sampled.clone()
        } else {
            input.before.clone()
        };
        let expected = match value {
            'x' => s.formula.logic_x(1, false),
            'z' => s.formula.logic_z(1, false),
            c => s.formula.logic_known(1, u64::from(c == '1'), false),
        };
        s.formula.same_value(actual, expected)
    }

    fn enabled(&mut self) -> BoolTerm {
        let before = self.holds("Disabled", false);
        let after = self.holds("Disabled", true);
        uncancelled(
            &mut self.step.system.formula,
            self.event.clone(),
            before,
            after,
        )
    }

    fn response(&mut self, invariant: Option<&str>) -> Region {
        let trigger = self.holds("Request", false);
        let goal = self.holds("Done", false);
        let uncancelled = self.enabled();
        let invariant = invariant.map(|name| (self.holds(name, false), self.holds(name, true)));
        let s = &mut self.step.system;
        let completed = s.formula.and(self.event.clone(), goal);
        let unfinished = s.formula.not(completed);
        let continuation = s.formula.and(uncancelled, unfinished);
        let entry = s.formula.and(self.event.clone(), trigger);
        let entry = s.formula.and(entry, continuation.clone());
        Region::new(
            &mut s.formula,
            self.step.domain.clone(),
            s.relation.clone(),
            entry,
            continuation,
            invariant,
        )
    }
}

fn check(assertions: &[BoolTerm], expected: Status) {
    for backend in Backend::ALL {
        let mut config = Config::new(env!("CARGO_BIN_EXE_vigil"));
        config.backends = vec![backend];
        let result = Portfolio::new(config)
            .unwrap()
            .check(&Query::new(assertions, &[]).unwrap())
            .unwrap();
        assert_eq!(result.status, expected, "{backend:?}");
    }
}

#[test]
fn rtl_establishes_and_preserves_pending_but_not_the_trigger() {
    let mut c = Case::load(RTL);
    let valid = c.response(Some("Pending"));
    check(std::slice::from_ref(&valid.entry), Status::Sat);
    for violation in valid.closure_violations(&mut c.step.system.formula) {
        check(&[violation], Status::Unsat);
    }
    let no_request = c.input("request", false, '0');
    check(&[valid.step, no_request], Status::Sat);
    let wrong = c.response(Some("Request"));
    let [_, preservation] = wrong.closure_violations(&mut c.step.system.formula);
    // The environment can withdraw request between samples while RTL retains pending.
    check(&[preservation], Status::Sat);
    let false_candidate = c.response(Some("Never"));
    let [establishment, _] = false_candidate.closure_violations(&mut c.step.system.formula);
    check(&[establishment], Status::Sat);
}

#[test]
fn only_a_sampled_response_finishes_the_wait() {
    let mut c = Case::load(RTL);
    let domain = c.response(Some("Pending"));
    let done = c.input("done", false, '1');
    let idle = c.step.system.formula.not(c.event.clone());
    check(&[domain.step.clone(), done.clone(), idle], Status::Sat);
    check(&[domain.step, done, c.event.clone()], Status::Unsat);
    let domain = c.response(None);
    let no_request = c.input("request", false, '0');
    check(&[domain.step, no_request], Status::Sat);
    let idle = c.step.system.formula.not(c.event.clone());
    check(&[domain.entry, idle], Status::Unsat);
}

#[test]
fn reset_between_events_cancels_and_nba_release_allows_new_attempts() {
    let mut c = Case::load(RTL);
    let enabled = c.enabled();
    let idle = c.step.system.formula.not(c.event.clone());
    let release = vec![
        c.step.system.relation.clone(),
        idle,
        c.input("rst_n", false, '0'),
        c.input("rst_n", true, '1'),
    ];
    check(&release, Status::Sat);
    let mut invalid = release;
    invalid.push(enabled);
    check(&invalid, Status::Unsat);

    let source = RTL.replace(
        "wire disabled = !rst_n;",
        "bit disabled = 1; always @(posedge clk) disabled <= !rst_n;",
    );
    let mut c = Case::load(&source);
    let domain = c.response(Some("Pending"));
    let old_disable = c.holds("Disabled", false);
    let release = c.input("rst_n", false, '1');
    check(&[domain.entry.clone(), old_disable, release], Status::Sat);
    let assert_reset = c.input("rst_n", false, '0');
    check(&[domain.entry, assert_reset], Status::Unsat);
}

#[test]
fn unknown_disable_is_not_a_cancellation_and_unknown_goal_is_not_success() {
    let mut c = Case::load(RTL);
    let domain = c.response(Some("Pending"));
    for value in ['x', 'z'] {
        let reset = c.input("rst_n", false, value);
        let done = c.input("done", false, value);
        check(
            &[domain.step.clone(), c.event.clone(), reset, done],
            Status::Sat,
        );
    }
}

#[test]
fn persistence_keeps_good_samples_in_the_transition_domain() {
    let mut c = Case::load(RTL);
    let good = c.holds("Done", false);
    let s = &mut c.step.system;
    let bad = s.formula.not(good.clone());
    let bad_sample = s.formula.and(c.event.clone(), bad);
    let continuation = s.formula.boolean(true);
    let domain = Region::new(
        &mut s.formula,
        c.step.domain.clone(),
        s.relation.clone(),
        bad_sample,
        continuation,
        None,
    );
    check(&[domain.step, c.event.clone(), good.clone()], Status::Sat);
    check(&[domain.entry.clone(), good], Status::Unsat);
    check(&[domain.entry], Status::Sat);
}
