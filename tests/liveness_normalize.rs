use vigil::ffi::CompileRequest;
use vigil::frontend;
use vigil::liveness::normalize::{self, Formula, Predicate};
use vigil::vir::*;

fn request(path: &std::path::Path) -> CompileRequest {
    CompileRequest {
        source_files: vec![path.to_string_lossy().into_owned()],
        top_modules: vec!["dut".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    }
}

fn load(properties: &[&str]) -> Design {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("design.sv");
    let assertions: String = properties
        .iter()
        .enumerate()
        .map(|(i, body)| format!("P{i}: assert property (@(posedge clk) {body});\n"))
        .collect();
    std::fs::write(
        &path,
        format!("module dut(input bit clk, p, q);\n{assertions}endmodule"),
    )
    .unwrap();
    frontend::lower(&request(&path)).unwrap().design
}

#[test]
fn prefix_and_cancellation_are_preserved_in_whole_tasks() {
    let design = load(&[
        "p |-> s_eventually q",
        "disable iff (q) s_eventually p",
        "(always s_eventually p) and (always s_eventually q)",
    ]);
    for (index, cancelled) in [(0, false), (1, true)] {
        let normalized = normalize::normalize(&design, design.properties()[index].id).unwrap();
        assert_eq!(normalized.disable.is_some(), cancelled);
        let plan = vigil::liveness::tasks::Plan::cnf(&normalized).unwrap();
        let task = plan.select(None).unwrap();
        assert_eq!(task.id, "whole");
        assert_eq!(task.formula, normalized.formula);
        assert!(
            task.bad.is_none(),
            "an obligation is not an acceptance-only rewrite"
        );
        assert!(plan.select(Some("clause-001")).is_err());
    }
    let normalized = normalize::normalize(&design, design.properties()[2].id).unwrap();
    let plan = vigil::liveness::tasks::Plan::cnf(&normalized).unwrap();
    assert!(
        plan.select(None).is_err(),
        "a conjunctive proof needs an explicit binding"
    );
    assert!(plan.select(Some("whole")).is_err());
    for task in &plan.subtasks {
        assert_eq!(plan.select(Some(&task.id)).unwrap().formula, task.formula);
    }
}

/// Independent infinite-word semantics on a finite stem followed by a loop.
/// F/G use least/greatest fixed points, not the normalizer's rewrite rules.
struct Lasso<'a> {
    design: &'a Design,
    states: Vec<u8>,
    loop_start: usize,
}

impl Lasso<'_> {
    fn next(&self, i: usize) -> usize {
        if i + 1 == self.states.len() {
            self.loop_start
        } else {
            i + 1
        }
    }

    fn shift(&self, value: Vec<bool>, cycles: u32) -> Vec<bool> {
        (0..value.len())
            .map(|mut i| {
                for _ in 0..cycles {
                    i = self.next(i);
                }
                value[i]
            })
            .collect()
    }

    fn future(&self, value: Vec<bool>, universal: bool) -> Vec<bool> {
        let mut result = vec![universal; value.len()];
        loop {
            let next: Vec<_> = (0..value.len())
                .map(|i| {
                    if universal {
                        value[i] && result[self.next(i)]
                    } else {
                        value[i] || result[self.next(i)]
                    }
                })
                .collect();
            if result == next {
                return result;
            }
            result = next;
        }
    }

    fn combine(&self, items: Vec<Vec<bool>>, conjunction: bool) -> Vec<bool> {
        (0..self.states.len())
            .map(|i| {
                if conjunction {
                    items.iter().all(|v| v[i])
                } else {
                    items.iter().any(|v| v[i])
                }
            })
            .collect()
    }

    fn expr(&self, id: ExprId, state: u8) -> bool {
        match &self.design.expression(id).kind {
            ExprKind::Signal(id) => match self.design.signal(*id).name.as_str() {
                "p" => state & 1 != 0,
                "q" => state & 2 != 0,
                name => panic!("unexpected signal {name}"),
            },
            ExprKind::Unary {
                op: UnaryOp::Not,
                operand,
            } => !self.expr(*operand, state),
            other => panic!("unexpected test expression {other:?}"),
        }
    }

    fn source(&self, id: TemporalId) -> Vec<bool> {
        use BinaryTemporalOp as B;
        use UnaryTemporalOp as U;
        match &self.design.temporal(id).kind {
            TemporalExprKind::Simple {
                expression,
                repetition: None,
            } => self
                .states
                .iter()
                .map(|s| self.expr(*expression, *s))
                .collect(),
            TemporalExprKind::Unary { op, operand, range } => {
                let value = self.source(*operand);
                match op {
                    U::Not => value.into_iter().map(|x| !x).collect(),
                    U::NextTime | U::SNextTime => self.shift(value, range.map_or(1, |r| r.min())),
                    U::Always | U::SAlways | U::Eventually | U::SEventually => {
                        let universal = matches!(op, U::Always | U::SAlways);
                        if let Some(range) = range
                            && let Some(max) = range.max()
                        {
                            self.combine(
                                (range.min()..=max)
                                    .map(|n| self.shift(value.clone(), n))
                                    .collect(),
                                universal,
                            )
                        } else {
                            self.shift(self.future(value, universal), range.map_or(0, |r| r.min()))
                        }
                    }
                }
            }
            TemporalExprKind::Binary { op, left, right } => {
                let left = self.source(*left);
                let mut right = self.source(*right);
                if *op == B::NonOverlappedImplication {
                    right = self.shift(right, 1);
                }
                left.into_iter()
                    .zip(right)
                    .map(|(l, r)| match op {
                        B::And => l && r,
                        B::Or => l || r,
                        B::Implies | B::OverlappedImplication | B::NonOverlappedImplication => {
                            !l || r
                        }
                        B::Iff => l == r,
                        _ => panic!("unexpected test binary {op:?}"),
                    })
                    .collect()
            }
            other => panic!("unexpected test temporal {other:?}"),
        }
    }

    fn predicate(&self, p: &Predicate) -> Vec<bool> {
        match p {
            Predicate::Source {
                expression,
                negated,
            } => self
                .source(*expression)
                .into_iter()
                .map(|v| v != *negated)
                .collect(),
            Predicate::And(items) => {
                self.combine(items.iter().map(|p| self.predicate(p)).collect(), true)
            }
            Predicate::Or(items) => {
                self.combine(items.iter().map(|p| self.predicate(p)).collect(), false)
            }
            Predicate::Next { cycles, operand } => self.shift(self.predicate(operand), *cycles),
        }
    }

    fn formula(&self, f: &Formula) -> Vec<bool> {
        match f {
            Formula::Finite(p) => self.predicate(p),
            Formula::And(items) => {
                self.combine(items.iter().map(|f| self.formula(f)).collect(), true)
            }
            Formula::Or(items) => {
                self.combine(items.iter().map(|f| self.formula(f)).collect(), false)
            }
            Formula::InfinitelyOften(p) => self.future(self.future(self.predicate(p), false), true),
            Formula::EventuallyAlways(p) => {
                self.future(self.future(self.predicate(p), true), false)
            }
            Formula::Eventually(f) => self.future(self.formula(f), false),
            Formula::Always(f) => self.future(self.formula(f), true),
            Formula::Next { cycles, operand } => self.shift(self.formula(operand), *cycles),
        }
    }
}

#[test]
fn rewrites_and_bad_run_complements_preserve_infinite_trace_semantics() {
    let properties = [
        "s_eventually p",
        "always s_eventually p",
        "s_eventually always p",
        "(s_eventually always p) implies (always s_eventually q)",
        "(always s_eventually p) or (s_eventually always q)",
        "(s_eventually always p) or (s_eventually always q)",
        "(always s_eventually p) implies (always s_eventually q)",
        "(always s_eventually p) implies (s_eventually always q)",
        "(s_eventually always p) implies (s_eventually always q)",
        "not ((always s_eventually p) and (s_eventually always q))",
        "(always s_eventually p) iff (s_eventually always q)",
        "always s_eventually (p and s_eventually q)",
        "always s_eventually (p and always q)",
        "s_eventually always (p or s_eventually q)",
        "s_eventually always (p or always q)",
        "always s_eventually (p and q)",
        "always s_eventually (p or q)",
        "(always s_eventually p) or (always s_eventually q)",
        "(s_eventually always p) implies ((always s_eventually q) and (always s_eventually !q))",
        "((always s_eventually p) and (always s_eventually q)) or ((always s_eventually !p) and (always s_eventually !q))",
        "((always s_eventually p) or (s_eventually always q)) or (always s_eventually q)",
        "s_eventually always (p and q)",
        "(s_eventually always p) and (s_eventually always q)",
        "(s_eventually always p) or (s_eventually always q)",
        "((s_eventually always p) and (always s_eventually q)) or ((s_eventually always q) and (always s_eventually p))",
        "(s_eventually always p) or (s_eventually always q) or (always s_eventually (p and q))",
        "s_eventually always (p or q)",
        "s_nexttime s_eventually p",
        "s_eventually (p and s_nexttime q)",
        "nexttime[3] s_eventually p",
        "always s_eventually (p and s_nexttime q)",
        "always s_eventually (p or s_nexttime q)",
        "always s_eventually[2:$] p",
        "s_eventually always[2:$] p",
        "always s_eventually (p and s_eventually[0:3] q)",
        "always s_eventually (p and always[0:3] q)",
        "always s_eventually always s_eventually p",
        "s_eventually always s_eventually always p",
        "p |-> s_eventually q",
        "p |=> s_eventually q",
        "always (p implies s_eventually q)",
        "not (p |-> s_eventually q)",
    ];
    let design = load(&properties);
    for (property, spelling) in design.properties().iter().zip(properties) {
        let normalized = normalize::normalize(&design, property.id).unwrap();
        let bad = normalized.formula.negated();
        let plan = vigil::liveness::tasks::Plan::cnf(&normalized).unwrap();
        let conjunction = Formula::And(plan.subtasks.iter().map(|t| t.formula.clone()).collect());
        for len in 1..=4 {
            for word in 0..(1 << (2 * len)) {
                for loop_start in 0..len {
                    let lasso = Lasso {
                        design: &design,
                        states: (0..len).map(|i| ((word >> (2 * i)) & 3) as u8).collect(),
                        loop_start,
                    };
                    let original = lasso.future(lasso.source(normalized.body), true);
                    for task in &plan.subtasks {
                        if let Some(bad) = &task.bad {
                            let clause = lasso.formula(&task.formula);
                            assert_eq!(
                                lasso.formula(&bad.formula()),
                                clause.iter().map(|v| !v).collect::<Vec<_>>(),
                                "joint bad execution: {spelling}, states={:?}, loop={loop_start}",
                                lasso.states
                            );
                        }
                    }
                    assert_eq!(
                        lasso.formula(&conjunction),
                        original,
                        "task decomposition: {spelling}"
                    );
                    assert_eq!(
                        lasso.formula(&normalized.formula),
                        original,
                        "{spelling}, states={:?}, loop={loop_start}, normalized={:?}",
                        lasso.states,
                        normalized.formula
                    );
                    assert_eq!(
                        lasso.formula(&bad),
                        original.iter().map(|v| !v).collect::<Vec<_>>(),
                        "bad-run complement: {spelling}"
                    );
                }
            }
        }
    }
}

#[test]
fn response_keeps_the_single_unanswered_request_and_simultaneity_is_preserved() {
    let design = load(&[
        "p |-> s_eventually q",
        "(always s_eventually p) implies (always s_eventually q)",
        "always s_eventually (p and q)",
        "(always s_eventually p) and (always s_eventually q)",
        "s_eventually always (p or q)",
        "(s_eventually always p) or (s_eventually always q)",
    ]);
    let normalized: Vec<_> = design
        .properties()
        .iter()
        .map(|p| normalize::normalize(&design, p.id).unwrap())
        .collect();
    assert!(!normalized[0].formula.is_acceptance());
    assert!(normalized[1].formula.is_acceptance());
    let unanswered = Lasso {
        design: &design,
        states: vec![1, 0],
        loop_start: 1,
    };
    assert!(!unanswered.formula(&normalized[0].formula)[0]);
    assert!(unanswered.formula(&normalized[1].formula)[0]);
    let alternate = Lasso {
        design: &design,
        states: vec![1, 2],
        loop_start: 0,
    };
    assert!(!alternate.formula(&normalized[2].formula)[0]);
    assert!(alternate.formula(&normalized[3].formula)[0]);
    assert!(alternate.formula(&normalized[4].formula)[0]);
    assert!(!alternate.formula(&normalized[5].formula)[0]);
}

#[test]
fn neuralmc_property_families_normalize_from_the_actual_rtl() {
    for case in [
        "LIV-000001",
        "LIV-000013",
        "LIV-000053",
        "LIV-000072",
        "LIV-000154",
    ] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("benchmark/Liveness/cases")
            .join(case)
            .join("case.json");
        let case_input = vigil::case::Case::read(&path).unwrap();
        let lowered = frontend::lower(&case_input.request).unwrap();
        let design = &lowered.design;
        let target = design
            .properties()
            .iter()
            .find(|p| p.name == "liveness_a")
            .unwrap();
        let normalized = normalize::normalize(design, target.id).unwrap();
        assert!(
            normalized.formula.is_acceptance(),
            "{case}: {:?}",
            normalized.formula
        );
        assert!(normalized.formula.negated().is_acceptance());
    }
}

#[test]
fn finite_sequences_keep_original_bounds_strength_and_source() {
    let design = load(&[
        "always s_eventually strong(p ##[0:3] q[*2:4])",
        "always s_eventually weak(p ##[1:2] q)",
        "s_eventually always (p or always[0:3] q)",
    ]);
    for property in design.properties() {
        let normalized = normalize::normalize(&design, property.id).unwrap();
        assert!(normalized.formula.is_acceptance());
    }
    for index in 0..2 {
        let normalized = normalize::normalize(&design, design.properties()[index].id).unwrap();
        let Formula::InfinitelyOften(Predicate::Source {
            expression,
            negated: false,
        }) = normalized.formula
        else {
            panic!("finite SVA sequence was not retained");
        };
        let node = design.temporal(expression);
        let TemporalExprKind::StrongWeak { strength, sequence } = node.kind else {
            panic!()
        };
        assert_eq!(
            strength,
            if index == 0 {
                Strength::Strong
            } else {
                Strength::Weak
            }
        );
        assert!(node.source.is_some());
        let TemporalExprKind::SequenceConcat(ref items) = design.temporal(sequence).kind else {
            panic!()
        };
        assert_eq!(items[1].delay.max(), Some(if index == 0 { 3 } else { 2 }));
    }
}

#[test]
fn unbounded_waits_are_not_misclassified_as_finite_predicates() {
    for body in [
        "s_eventually strong(p ##[0:$] q)",
        "s_eventually strong(p[->2])",
        "s_eventually strong(p[=2])",
        "(p ##1 q) |-> s_eventually p",
        "p s_until q",
    ] {
        let design = load(&[body]);
        assert!(
            normalize::normalize(&design, design.properties()[0].id).is_err(),
            "{body}"
        );
    }
}
