use super::*;
use crate::symbolic::formula::{Node, reachable};
use std::collections::{HashMap, HashSet};

// Compare unsliced DAGs (not just SAT verdicts). Independent builds give each
// input a fresh namespace; adding history equations can reassociate conjunctions.
fn equivalent(left: &[Term], right: &[Term]) {
    let inputs = |roots: &[Term]| {
        let mut map = BTreeMap::new();
        for t in reachable(roots) {
            if let Node::Input(name) = t.node() {
                assert!(map.insert(name.clone(), t.clone()).is_none());
            }
        }
        map
    };
    fn conjuncts(t: Term) -> HashSet<Term> {
        let mut out = HashSet::new();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if let Node::App(op, args) = t.node()
                && op == "and"
            {
                stack.extend_from_slice(args);
            } else {
                out.insert(t);
            }
        }
        out
    }
    let a = inputs(left);
    let b = inputs(right);
    assert!(a.keys().eq(b.keys()));
    let rename: HashMap<_, _> = b
        .into_iter()
        .map(|(name, t)| (t, a[&name].clone()))
        .collect();
    let aligned = Formula::default().substitute(right, &rename);
    assert_eq!(left.len(), aligned.len());
    for (a, b) in left.iter().zip(aligned) {
        assert_eq!(conjuncts(a.clone()), conjuncts(b));
    }
}

fn roots(s: &mut TransitionSystem, design: &Design) -> Vec<Term> {
    let (domain, schedule) = s.clock_constraints();
    let mut out = vec![
        s.relation.clone(),
        s.transitions[0].relation.clone(),
        domain,
        schedule,
        s.declaration_initial.clone(),
        s.input_protocol.clone(),
        s.source_language.0.clone(),
        s.source_symbolic.0.clone(),
        s.initial_state(design, &InitialOptions::default())
            .unwrap()
            .predicate,
    ];
    out.extend(s.commit_pulses.values().cloned());
    out.extend(s.histories.iter().filter_map(|h| h.gate.clone()));
    let mut out: Vec<Term> = out.into_iter().map(Into::into).collect();
    for v in s
        .pre_expressions
        .values()
        .chain(s.rigid_locals.values())
        .chain(s.expressions.values())
        .chain(s.post_expressions.values())
        .chain(s.observations.values().flat_map(|(a, b)| [a, b]))
        .chain(
            s.histories
                .iter()
                .flat_map(|h| [&h.before, &h.after, &h.initial, &h.sampled, &h.value]),
        )
    {
        out.extend([v.payload(), v.special()]);
    }
    out
}

#[test]
fn one_rtl_base_matches_fresh_frames_and_history_domains_across_candidates() {
    use crate::{ffi::CompileRequest, frontend};
    let dir = tempfile::tempdir().unwrap();
    let rtl = dir.path().join("dut.sv");
    std::fs::write(&rtl, r#"module dut(input bit clk, en, input logic [1:0] data);
        logic [1:0] q=0; bit cancel=0; wire [1:0] comb = q ^ data; bit [31:0] seed; initial seed=$urandom;
        typedef struct {bit lo; logic hi;} mix_t; mix_t rec;
        always_ff @(posedge clk) begin rec.lo<=en; rec.hi<=data[1]; cancel<=1; cancel<=0; q <= $past(data,1,en,@(posedge clk)); end
        property captured; logic [1:0] saved;
            en ##0 (1'b1, saved=data) |-> s_eventually (q == saved);
        endproperty
        Goal: assert property (@(posedge clk) disable iff (cancel) captured);
        endmodule"#).unwrap();
    let req = CompileRequest {
        allow_hierarchical_const: false,
        source_files: vec![rtl.display().to_string()],
        top_modules: vec!["dut".into()],
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    };
    let graph = r#"(* vig_target="Goal" *) module P;
        (* vig_node, vig_initial *) property All; 1'b1; endproperty
        (* vig_edge, vig_from="All", vig_to="All" *) property Stay; 1'b1; endproperty
        (* vig_ghost *) bit g;
        (* vig_ghost_init,vig_on="g" *) property I; 1'b0; endproperty
        (* vig_ghost_next,vig_on="g" *) property N; g; endproperty
        (* vig_ghost *) logic [1:0] slots[2];
        (* vig_ghost_init,vig_on="slots" *) property SI; '{default:2'd0}; endproperty
        (* vig_ghost_next,vig_on="slots" *) property SN; slots; endproperty
        (* vig_observe="cancel_history",vig_of="cancel0_since" *) bit seen;
        (* vig_observe="history",vig_of="pending" *) bit pending;
        (* vig_observe="sampled_operand",vig_of="ap0" *) logic [1:0] operand;
        (* vig_observe="local_var",vig_of="saved" *) logic [1:0] saved_v;
        (* vig_observe="schedule_before",vig_of="dut#0:dut#1" *) bit earlier;
        let prev=$past(comb,3,en,@(posedge clk));
        (* vig_rank,vig_region="All" *) property R; $past(prev,1,en,@(posedge clk)); endproperty
        (* vig_rank_part,vig_on="R" *) property Hi; ($past(rec,1,en,@(posedge clk))).hi; endproperty
        (* vig_lemma *) property L; g && slots[0]==0 && !seen; endproperty
        endmodule"#;
    let load = |graph: &str| frontend::lower_with_model(&req, graph, "proof.sva").unwrap();
    let first = load(graph);
    let fixed = &first.rtl_design;
    let source =
        crate::logic::source::SourceContract::read(fixed, first.graph.contract().target.unwrap())
            .unwrap();
    assert_eq!(source.rigid_locals.len(), 1);
    let condition = source.cancellations[0].condition;
    let clocks = [r#"{"signal":"clk","rate_inputs":["data"]}"#.parse().unwrap()];
    let base = RtlTransitionBase::build(
        fixed,
        Default::default(),
        [condition],
        &source.rigid_locals,
        &clocks,
    )
    .unwrap();
    let second = load(&graph.replace("comb,3", "comb,1").replace("g &&", "!g &&"));
    let mut lengths = vec![];
    for m in [&first, &second, &first] {
        assert_eq!(&m.rtl_design, fixed);
        let d = &m.design.design;
        let mut requested = m.graph.state_expressions();
        requested.push(condition);
        requested.extend(source.atoms.values());
        requested.extend(m.graph.ranks()[0].components().map(|(_, id)| id));
        let random = ExprId(
            d.expressions
                .iter()
                .position(|e| matches!(e.kind, ExprKind::Urandom))
                .unwrap() as u32,
        );
        assert!(base.instantiate(d, &requested, [random]).is_err());
        let probe = ExprId(
            d.expressions
                .iter()
                .position(|e| {
                    matches!(
                        e.kind,
                        ExprKind::Binary {
                            op: BinaryOp::BitXor,
                            ..
                        }
                    )
                })
                .unwrap() as u32,
        );
        let mut cached = base.instantiate(d, &requested, [probe]).unwrap();
        assert!(
            cached.pre_expressions.contains_key(&probe)
                && cached.post_expressions.contains_key(&probe)
        );
        let mut fresh = TransitionSystem::with_cancellations(
            d,
            &requested,
            Default::default(),
            [condition].into_iter(),
            [probe].into_iter(),
            &source.rigid_locals,
            &clocks,
        )
        .unwrap();
        assert_eq!(cached.observations.len(), 7);
        assert!(cached.commit_pulses.contains_key(&condition));
        assert_eq!(
            cached
                .histories
                .iter()
                .map(|h| (&h.operands, h.depth, h.clock, h.edge))
                .collect::<Vec<_>>(),
            fresh
                .histories
                .iter()
                .map(|h| (&h.operands, h.depth, h.clock, h.edge))
                .collect::<Vec<_>>()
        );
        lengths.push(cached.histories.len());
        equivalent(&roots(&mut fresh, d), &roots(&mut cached, d));
    }
    assert_eq!(lengths[0], lengths[2]);
    assert_eq!(lengths[0], lengths[1] + 2);
}
