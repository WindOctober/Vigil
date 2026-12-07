//! Read-only SMT-LIB rendering of the DAG sent to native workers.
use super::{Query, Sort, WireNode, WireTerm};
use std::io::{self, Write};

fn sort(s: Sort) -> String {
    match s {
        Sort::Bool => "Bool".into(),
        Sort::Array { index, element } => {
            format!("(Array (_ BitVec {index}) (_ BitVec {element}))")
        }
        Sort::Bits(w) => format!("(_ BitVec {w})"),
    }
}
fn app(out: &mut impl Write, op: &str, args: &[WireTerm]) -> io::Result<()> {
    write!(out, "({op}")?;
    for arg in args {
        write!(out, " n{}", arg.0)?;
    }
    write!(out, ")")
}
impl Query {
    pub fn write_smt2(&self, out: impl Write) -> io::Result<()> {
        let mut out = io::BufWriter::new(out);
        let nodes = &self.wire.nodes;
        let quantified = nodes
            .iter()
            .any(|(_, n)| matches!(n, WireNode::Forall { .. }));
        writeln!(
            out,
            "(set-logic {})",
            match (
                nodes.iter().any(|(s, _)| matches!(s, Sort::Array { .. })),
                quantified
            ) {
                (true, true) => "ABV",
                (true, false) => "QF_ABV",
                (false, true) => "BV",
                (false, false) => "QF_BV",
            }
        )?;
        for (i, (s, n)) in nodes.iter().enumerate() {
            let ty = sort(*s);
            if let WireNode::Input(name) = n {
                writeln!(out, "(declare-fun {name} () {ty})")?;
            }
            write!(out, "(define-fun n{i} () {ty} ")?;
            match n {
                WireNode::Input(name) => write!(out, "{name}")?,
                WireNode::Bool(v) => write!(out, "{v}")?,
                WireNode::ConstArray(b) => write!(out, "((as const {ty}) #b{b})")?,
                WireNode::Bits(b) => write!(out, "#b{b}")?,
                WireNode::App(op, args) => app(&mut out, op, args)?,
                WireNode::Forall { variables, body } => {
                    write!(out, "(forall (")?;
                    let mut dependent = vec![false; i];
                    for &v in variables {
                        dependent[v as usize] = true;
                        write!(out, "(n{v} {})", sort(nodes[v as usize].0))?;
                    }
                    writeln!(out, ")")?;
                    // Global nullary definitions cannot capture bound variables.
                    // Rebind dependent applications inside the quantifier in DAG order.
                    let mut count = 0;
                    for (j, (_, inner)) in nodes.iter().enumerate().take(*body as usize + 1) {
                        if let WireNode::App(op, args) = inner
                            && args.iter().any(|a| dependent[a.0])
                        {
                            dependent[j] = true;
                            write!(out, "(let ((n{j} ")?;
                            app(&mut out, op, args)?;
                            writeln!(out, "))")?;
                            count += 1;
                        }
                    }
                    write!(out, "n{body}{}", ")".repeat(count + 1))?;
                }
            }
            writeln!(out, ")")?;
        }
        for a in &self.wire.assertions {
            writeln!(out, "(assert n{a})")?;
        }
        for (i, n) in self.wire.observations.iter().enumerate() {
            writeln!(out, "; observation {i}: n{n}")?;
        }
        writeln!(out, "(check-sat)")?;
        out.flush()
    }
}
