//! Bounded projections of certificate expressions. These are observations, never premises.
use super::{Frame, witness::digits};
use crate::{
    solver::ModelValue,
    symbolic::{
        formula::Term,
        logic::{Logic, shape},
        qualified_name,
        transition::TransitionSystem,
    },
    vir::*,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub(super) const LIMIT: usize = 16;

fn children(kind: &ExprKind) -> Vec<ExprId> {
    use ExprKind::*;
    match kind {
        Unary { operand, .. }
        | Cast { value: operand, .. }
        | IntegralCall {
            argument: operand, ..
        }
        | Member { value: operand, .. } => vec![*operand],
        Binary { left, right, .. }
        | ElementSelect {
            value: left,
            index: right,
        }
        | Replication {
            count: left,
            value: right,
        } => vec![*left, *right],
        RangeSelect { value, selection } => vec![*value, selection.left, selection.right],
        Ternary {
            condition,
            when_true,
            when_false,
        } => vec![*condition, *when_true, *when_false],
        Inside { value, items } => std::iter::once(*value)
            .chain(items.iter().flat_map(|i| i.operands()))
            .collect(),
        EnumStep {
            receiver, count, ..
        } => std::iter::once(*receiver).chain(*count).collect(),
        Concat(v) | AssignmentPattern(v) | ArrayConstant(v) => v.clone(),
        StreamingConcat(s) => s.streams.iter().map(|e| e.operand).collect(),
        Call { arguments, .. } => arguments
            .iter()
            .filter_map(|a| match a {
                CallArgument::Input(id) => Some(*id),
                _ => None,
            })
            .collect(),
        SampledValue(SampledValueExpr::Past {
            value, ticks, gate, ..
        }) => [*value].into_iter().chain(*ticks).chain(*gate).collect(),
        SampledValue(
            SampledValueExpr::Sampled { value } | SampledValueExpr::ValueChange { value, .. },
        ) => vec![*value],
        _ => vec![],
    }
}

/// Visit the value and every selector of nested projections, but report only the
/// outermost packed leaf (not an entire struct alongside each field).
fn walk(design: &Design, roots: &[ExprId], mut visit: impl FnMut(ExprId, bool)) {
    let mut stack: Vec<_> = roots.iter().rev().map(|&id| (id, true)).collect();
    let mut seen = BTreeSet::new();
    while let Some((id, select)) = stack.pop() {
        if !seen.insert((id, select)) {
            continue;
        }
        let e = design.expression(id);
        let projection = matches!(
            e.kind,
            ExprKind::Member { .. } | ExprKind::ElementSelect { .. } | ExprKind::RangeSelect { .. }
        );
        let packed = select
            && (projection || matches!(e.kind, ExprKind::Signal(_)))
            && !e.ty.is_unpacked_storage()
            && shape(&e.ty).is_ok_and(|(w, ..)| w <= 64);
        visit(id, packed);
        stack.extend(
            children(&e.kind)
                .into_iter()
                .enumerate()
                .rev()
                .map(|(i, c)| (c, (projection && i != 0) || (select && !packed))),
        );
    }
}

pub(super) fn signal_name(design: &Design, s: SignalId) -> String {
    let s = design.signal(s);
    qualified_name(design, s.scope, &s.name)
}
fn label(d: &Design, id: ExprId) -> String {
    use ExprKind::*;
    let text = match &d.expression(id).kind {
        Signal(s) => signal_name(d, *s),
        Constant(v) if v.width.get() <= 64 && v.x_mask.iter().chain(&v.z_mask).all(|&x| x == 0) => {
            let bits = v.value[0];
            if shape(&d.expression(id).ty).is_ok_and(|(_, signed, _)| signed) {
                let shift = 64 - v.width.get();
                (((bits << shift) as i64) >> shift).to_string()
            } else {
                bits.to_string()
            }
        }
        Member { value, field } => format!(
            "{}.{}",
            label(d, *value),
            d.expression(*value)
                .ty
                .record_field(*field)
                .map_or("?", |f| &f.name)
        ),
        ElementSelect { value, index } => format!("{}[{}]", label(d, *value), label(d, *index)),
        RangeSelect {
            value,
            selection: s,
        } => format!(
            "{}[{}{}{}]",
            label(d, *value),
            label(d, s.left),
            match s.kind {
                RangeSelectionKind::Simple => ":",
                RangeSelectionKind::IndexedUp => "+:",
                RangeSelectionKind::IndexedDown => "-:",
            },
            label(d, s.right)
        ),
        _ => return format!("expr#{}", id.0),
    };
    if text.chars().count() > 80 {
        format!("{}…#{}", text.chars().take(66).collect::<String>(), id.0)
    } else {
        text
    }
}

fn projects_alias(d: &Design, mut id: ExprId) -> bool {
    loop {
        match d.expression(id).kind {
            ExprKind::Member { value, .. }
            | ExprKind::ElementSelect { value, .. }
            | ExprKind::RangeSelect { value, .. }
            | ExprKind::Cast { value, .. } => id = value,
            ExprKind::Variable(_) => return true,
            _ => return false,
        }
    }
}

pub(super) struct ExprProbes {
    pub fields: Vec<(String, ExprId)>,
    signals: BTreeMap<ExprId, SignalId>,
    pub omitted: usize,
}
impl ExprProbes {
    pub fn select(d: &Design, roots: &[ExprId], limit: usize) -> Self {
        let mut fields = Vec::new();
        let mut names = BTreeSet::new();
        let mut collect = |roots: &[ExprId], fields: &mut Vec<(String, ExprId)>| {
            walk(d, roots, |id, packed| {
                if packed && !projects_alias(d, id) {
                    let name = label(d, id);
                    if names.insert(name.clone()) && fields.len() < limit {
                        fields.push((name, id));
                    }
                }
            })
        };
        collect(roots, &mut fields);
        if fields.len() < limit {
            let signals: BTreeSet<_> = fields
                .iter()
                .filter_map(|(_, id)| match d.expression(*id).kind {
                    ExprKind::Signal(s) => Some(s),
                    _ => None,
                })
                .collect();
            if !signals.is_empty() {
                let mut drivers: Vec<_> = d
                    .continuous_assignments()
                    .iter()
                    .filter_map(|driver| {
                        if let ExprKind::Assignment(a) = &d.expression(driver.assignment).kind
                            && let LValue::Signal(s) = a.target
                            && signals.contains(&s)
                        {
                            Some(a.value)
                        } else {
                            None
                        }
                    })
                    .collect();
                drivers.sort_by_key(|&id| matches!(d.expression(id).kind, ExprKind::Signal(_)));
                collect(&drivers, &mut fields);
            }
        }
        let signals = fields
            .iter()
            .filter_map(|(_, id)| match d.expression(*id).kind {
                ExprKind::Signal(s) => Some((*id, s)),
                _ => None,
            })
            .collect();
        Self {
            omitted: names.len() - fields.len(),
            fields,
            signals,
        }
    }
    pub fn ids(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.fields.iter().map(|(_, id)| *id)
    }
    pub fn bound<'a>(&'a self, sys: &'a TransitionSystem) -> impl Iterator<Item = Field<'a>> {
        self.fields.iter().filter_map(|(name, id)| {
            let (a, b) = sys
                .pre_expressions
                .get(id)
                .zip(sys.post_expressions.get(id))
                .or_else(|| {
                    let signal = *self.signals.get(id)?;
                    sys.updates
                        .iter()
                        .find(|u| u.signal == signal)
                        .map(|u| (&u.before, &u.after))
                        .or_else(|| {
                            sys.inputs
                                .iter()
                                .find(|i| i.signal == signal)
                                .map(|i| (&i.before, &i.sampled))
                        })
                })?;
            Some((name.as_str(), a, b))
        })
    }
}
pub(super) fn references(
    d: &Design,
    roots: &[ExprId],
) -> (BTreeSet<SignalId>, BTreeSet<VariableId>) {
    let mut signals = BTreeSet::new();
    let mut vars = BTreeSet::new();
    walk(d, roots, |id, _| match d.expression(id).kind {
        ExprKind::Signal(s) => {
            signals.insert(s);
        }
        ExprKind::Variable(v) => {
            vars.insert(v);
        }
        _ => (),
    });
    (signals, vars)
}

pub(super) type Field<'a> = (&'a str, &'a Logic, &'a Logic);
pub(super) const BOTH: &[Frame] = &[Frame::Before, Frame::After];
pub(super) type Framed<'a> = (&'a str, Frame, &'a Logic);
pub(super) fn framed<'a>(
    (name, a, b): Field<'a>,
    frames: &'static [Frame],
) -> impl Iterator<Item = Framed<'a>> {
    frames
        .iter()
        .map(move |&f| (name, f, if f == Frame::Before { a } else { b }))
}
pub(super) fn terms(fields: &[Field], frames: &'static [Frame]) -> Vec<Term> {
    fields
        .iter()
        .flat_map(|&f| framed(f, frames))
        .flat_map(|(_, _, v)| [v.payload(), v.special()])
        .collect()
}
pub(super) fn read_bits(rails: &[ModelValue]) -> Option<String> {
    match rails {
        [ModelValue::Bits(a), ModelValue::Bits(b)] => Some(digits(a, b)),
        _ => None,
    }
}
pub(super) fn compact(a: &str, b: Option<&str>) -> Value {
    match b {
        Some(b) if a != b => json!([a, b]),
        _ => json!(a),
    }
}
pub(super) fn unknown(bits: &str) -> bool {
    bits.contains(['x', 'z'])
}
pub(super) fn format_rtl_signals(
    result: &mut Value,
    fields: impl IntoIterator<Item = (String, String, Option<String>, bool)>,
) {
    let mut entries: Vec<_> = fields.into_iter().collect();
    entries.sort_by_key(|(_, a, b, direct)| {
        (
            !direct,
            !(unknown(a) || b.as_deref().is_some_and(unknown)),
            !b.as_ref().is_some_and(|b| b != a),
        )
    });
    let omitted = entries.len().saturating_sub(LIMIT);
    let mut unknowns = Vec::new();
    let mut values = BTreeMap::new();
    for (name, a, b, _) in entries.into_iter().take(LIMIT) {
        if unknown(&a) || b.as_deref().is_some_and(unknown) {
            unknowns.push(name.clone());
        }
        values.insert(name, compact(&a, b.as_deref()));
    }
    result["rtl_signals"] = json!(values);
    if !unknowns.is_empty() {
        result["unknown_signals"] = json!(unknowns);
    }
    if omitted > 0 {
        result["omitted_signals"] = omitted.into();
    }
}

/// Coverage already owns a cone-live model; rank its signals without re-solving.
pub(super) fn format_coverage(
    design: &Design,
    graph: &crate::abstraction::Graph,
    check: &super::Check,
    result: &mut Value,
) {
    let roots: Vec<_> = match check.obligation {
        super::Obligation::InitialCoverage => {
            graph.initial_nodes().map(|(_, n)| n.predicate).collect()
        }
        super::Obligation::SuccessorCoverage(n) => std::iter::once(graph.nodes()[n.0].predicate)
            .chain(
                graph
                    .successors(n)
                    .filter(|e| check.transition.is_none_or(|t| e.transitions.contains(t)))
                    .flat_map(|e| [e.guard, graph.nodes()[e.to.0].predicate]),
            )
            .collect(),
        _ => return,
    };
    let (direct, _) = references(design, &roots);
    let mut signals = BTreeMap::<_, [Option<&str>; 2]>::new();
    for v in &check.witness {
        signals.entry(v.signal).or_default()[usize::from(v.frame == Frame::After)] = Some(&v.bits);
    }
    format_rtl_signals(
        result,
        signals.into_iter().filter_map(|(id, [a, b])| {
            Some((
                signal_name(design, id),
                a?.to_owned(),
                b.map(str::to_owned),
                direct.contains(&id),
            ))
        }),
    );
}

pub(super) fn explain_coverage(
    ctx: &super::reachability::Context,
    design: &Design,
    sys: &TransitionSystem,
    check: &super::Check,
    result: &mut Value,
) {
    let Some(focused) = result["rtl_signals"].as_object() else {
        return;
    };
    let fields: Vec<_> = check
        .witness
        .iter()
        .filter(|v| v.frame == Frame::Before)
        .filter_map(|v| {
            let name = signal_name(design, v.signal);
            if !focused.contains_key(&name) {
                return None;
            }
            let (pre, post) = sys
                .updates
                .iter()
                .find(|u| u.signal == v.signal)
                .map(|u| (&u.before, &u.after))
                .or_else(|| {
                    sys.inputs
                        .iter()
                        .find(|i| i.signal == v.signal)
                        .map(|i| (&i.before, &i.sampled))
                })?;
            Some((name, pre, post))
        })
        .collect();
    ctx.explain(
        &mut sys.formula.clone(),
        fields.iter().map(|(n, a, b)| (n.as_str(), *a, *b)),
        result,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        abstraction::NodeId,
        ffi::CompileRequest,
        solver::{Answer, Config, Portfolio, Status},
        verification::{Check, Obligation, SignalValue, reachability},
    };

    #[test]
    fn successor_coverage_binds_the_escape_source_to_the_transition_image() {
        // A caller-supplied step domain that always clears q. The missing
        // edge admits the local escape 1 -> 0 but nothing steps INTO q=1.
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("dut.sv");
        std::fs::write(
            &path,
            "module dut(input bit clk); bit q=0; always_ff @(posedge clk) q<=0; endmodule",
        )
        .unwrap();
        let model = crate::frontend::lower_with_model(
            &CompileRequest {
                source_files: vec![path.display().to_string()],
                top_modules: vec!["dut".into()],
                allow_hierarchical_const: false,
                include_dirs: vec![],
                defines: vec![],
                parameters: vec![],
            },
            r#"module P; (* vig_node,vig_initial *) property All; 1'b1; endproperty
            (* vig_edge,vig_from="All",vig_to="All" *) property Stay; !q; endproperty endmodule"#,
            "proof.sva",
        )
        .unwrap();
        let design = &model.design.design;
        let graph = &model.graph;
        let mut sys =
            TransitionSystem::with_expressions(design, &graph.state_expressions()).unwrap();
        let q = sys
            .updates
            .iter()
            .find(|u| design.signal(u.signal).name == "q")
            .unwrap();
        let f = &mut sys.formula;
        let one = f.logic_known(1, 1, false);
        let before = f.same_value(q.before.clone(), one.clone());
        let after = f.same_value(q.after.clone(), one);
        // Both contradiction queries simplify to false before worker launch;
        // this unit test does not depend on a pre-built CLI executable.
        let solver = Portfolio::new(Config::new(tmp.path().join("no-worker"))).unwrap();
        let ctx = reachability::Context {
            solver: &solver,
            initial: f.not(before),
            step: f.not(after),
        };
        let check = Check {
            obligation: Obligation::SuccessorCoverage(NodeId(0)),
            name: "All successor coverage".into(),
            transition: Some(sys.transitions[0].id),
            answer: Answer {
                status: Status::Sat,
                smt2: None,
                winner: None,
                model: vec![],
                attempts: vec![],
            },
            proof_witness: vec![],
            lemma_rtl_witness: None,
            witness: [(Frame::Before, "1"), (Frame::After, "0")]
                .map(|(frame, bits)| SignalValue {
                    signal: q.signal,
                    name: "q".into(),
                    frame,
                    bits: bits.into(),
                })
                .into(),
        };
        let mut result = json!({});
        format_coverage(design, graph, &check, &mut result);
        explain_coverage(&ctx, design, &sys, &check, &mut result);
        assert_eq!(result["reachability"], "unreachable_1step");
        assert_eq!(result["unreachable_cube"], json!({"dut.q":"1"}));
    }
}
