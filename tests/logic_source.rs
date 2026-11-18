use vigil::ffi::CompileRequest;
use vigil::frontend;
use vigil::logic::{
    ltl::{Binary, Ltl, Unary},
    source::SourceContract,
};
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

    fn formula(&self, f: &Ltl, atoms: &std::collections::BTreeMap<String, ExprId>) -> Vec<bool> {
        match f {
            Ltl::Constant(x) => vec![*x; self.states.len()],
            Ltl::Atom(name) => self
                .states
                .iter()
                .map(|s| self.expr(atoms[name], *s))
                .collect(),
            Ltl::Unary(op, x) => {
                let x = self.formula(x, atoms);
                match op {
                    Unary::Not => x.into_iter().map(|v| !v).collect(),
                    Unary::Next => self.shift(x, 1),
                    Unary::Eventually => self.future(x, false),
                    Unary::Always => self.future(x, true),
                    _ => panic!("unexpected past operator in original SVA"),
                }
            }
            Ltl::Binary(op, a, b) => {
                let a = self.formula(a, atoms);
                let b = self.formula(b, atoms);
                match op {
                    Binary::And => a.iter().zip(b).map(|(a, b)| *a && b).collect(),
                    Binary::Or => a.iter().zip(b).map(|(a, b)| *a || b).collect(),
                    _ => panic!("unexpected operator in extraction regression"),
                }
            }
        }
    }
}

#[test]
fn sva_extraction_preserves_infinite_sample_trace_semantics() {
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
        let source = SourceContract::read(&design, property.id).unwrap();
        let TemporalExprKind::Clocking {
            expression: body, ..
        } = design.temporal(property.expression).kind
        else {
            panic!()
        };
        for len in 1..=4 {
            for word in 0..(1 << (2 * len)) {
                for loop_start in 0..len {
                    let lasso = Lasso {
                        design: &design,
                        states: (0..len).map(|i| ((word >> (2 * i)) & 3) as u8).collect(),
                        loop_start,
                    };
                    assert_eq!(
                        lasso.formula(&source.contract.target, &source.atoms),
                        lasso.future(lasso.source(body), true),
                        "{spelling}, states={:?}, loop={loop_start}",
                        lasso.states
                    );
                }
            }
        }
    }
}

#[test]
fn unsupported_envelopes_and_sequence_endpoints_are_not_erased() {
    for body in [
        "disable iff (q) not (s_eventually p)",
        "s_eventually strong(p ##[0:$] q)",
        "s_eventually strong(p[->2])",
        "(p ##1 q) |-> s_eventually p",
        "always s_eventually strong(p ##[0:3] q[*2:4])",
    ] {
        let design = load(&[body]);
        assert!(
            SourceContract::read(&design, design.properties()[0].id).is_err(),
            "{body}"
        );
    }
}
