//! End-to-end Slang AST to owned VIR checks, not proof or simulation tests.
use std::path::PathBuf;
use vigil::ffi::CompileRequest;
use vigil::frontend::lower;
use vigil::vir::*;

fn lfsr_request(width: u32) -> CompileRequest {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    CompileRequest {
        source_files: vec![
            root.join("benchmark/Liveness/opentitan-fpv/local/prim_lfsr.sv")
                .display()
                .to_string(),
        ],
        allow_hierarchical_const: false,
        include_dirs: vec![
            root.join("benchmark/Liveness/opentitan-fpv/upstream/hw/ip/prim/rtl")
                .display()
                .to_string(),
        ],
        defines: vec!["FORMAL_LFSR_RETURN".into()],
        top_modules: vec!["prim_lfsr".into()],
        parameters: vec![format!("LfsrDw={width}")],
    }
}

fn fixture(top: &str) -> CompileRequest {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    CompileRequest {
        source_files: vec![
            root.join(format!("tests/fixtures/{top}.sv"))
                .display()
                .to_string(),
        ],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        top_modules: vec![top.into()],
        parameters: vec![],
    }
}

#[test]
fn unnamed_generate_references_are_read_only_and_opt_in_for_temporal_lemmas() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dut.sv");
    let mut request = fixture("dut");
    request.source_files = vec![path.display().to_string()];
    let rtl = r#"module lane; bit q; endmodule
        module dut(input bit clk);
          for (genvar k=2; k>=0; k-=2) begin : gen_ports
            if (1) begin lane u(); end
          end"#;
    std::fs::write(&path, format!("{rtl}\nendmodule")).unwrap();
    let lemmas = r#"(* vig_scope="dut" *) module L;
        (* vig_temporal_lemma *) property Ready;
          @(posedge clk) s_eventually gen_ports[0].genblk1.u.q;
        endproperty endmodule"#;
    let bind = |source| {
        vigil::frontend::Lowering::for_targets(&[])
            .with_lemmas(source, "lemmas.sva")
            .design(&request)
    };
    let design = bind(lemmas).unwrap().design;
    assert!(design.properties().iter().any(|p| p.name == "Ready"));
    let state = vigil::symbolic::State::arbitrary(&design).unwrap();
    for k in [0, 2] {
        state
            .resolve_signal(&format!("dut.gen_ports[{k}].genblk1.u.q"))
            .unwrap();
    }
    let write = lemmas.replace("gen_ports[0].genblk1.u.q;", "(gen_ports[0].genblk1.u.q++);");
    assert!(bind(&write).is_err());

    // The identical read is not a legal external name in a pure RTL session.
    std::fs::write(
        &path,
        format!("{rtl}\nwire x = gen_ports[0].genblk1.u.q;\nendmodule"),
    )
    .unwrap();
    let error = lower(&request).unwrap_err().to_string();
    assert!(
        error.contains("cannot reference unnamed generate block"),
        "{error}"
    );
}

#[test]
fn procedural_for_refuses_to_truncate_or_discard_induction_effects() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dut.sv");
    let mut request = fixture("dut");
    request.source_files = vec![path.to_string_lossy().into_owned()];
    for (header, stmt, diagnostic) in [
        ("int i=0; i<n; i++", "q <= i;", "symbolic for condition"),
        ("bit [1:0] i=0; i<4; i++", "q <= i;", "4096 iterations"),
        (
            "int i=0; i<3; i++",
            "if (n) i[0]=0;",
            "symbolic for condition",
        ),
        (
            "int i=0; i<3; i++",
            "@(posedge clk) q<=i;",
            "unsupported step statement",
        ),
    ] {
        std::fs::write(&path, format!("module dut(input bit clk, input int n, output int q); always @(posedge clk) for ({header}) {stmt} endmodule")).unwrap();
        let design = lower(&request).unwrap().design;
        let err = vigil::symbolic::transition::TransitionSystem::with_expressions(&design, &[])
            .unwrap_err()
            .to_string();
        assert!(err.contains(diagnostic), "{err}");
    }
}

#[test]
fn named_assertions_use_each_calls_bound_arguments_clock_and_repetition() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dut.sv");
    std::fs::write(
        &path,
        r#"
        package seqs;
            sequence pair(x, y); x ##2 y; endsequence
            sequence forward(sequence s); s; endsequence
        endpackage
        module dut(input bit clk, a, b);
            import seqs::*;
            property sampled_pair(x, y=a); @(negedge clk) pair(x,y); endproperty
            A: assert property (sampled_pair(b));
            B: assume property (@(posedge clk) forward(pair(a,b))[*2:3]);
        endmodule"#,
    )
    .unwrap();
    let mut request = fixture("dut");
    request.source_files = vec![path.to_string_lossy().into_owned()];
    let d = lower(&request).unwrap().design;
    assert_eq!(d.properties().len(), 2, "templates are not obligations");
    for (name, edge, kind, actuals) in [
        ("A", EdgeKind::NegEdge, PropertyKind::Assert, ["b", "a"]),
        ("B", EdgeKind::PosEdge, PropertyKind::Assume, ["a", "b"]),
    ] {
        let p = d.properties().iter().find(|p| p.name == name).unwrap();
        assert_eq!(p.kind, kind);
        let TemporalExprKind::Clocking {
            timing,
            mut expression,
        } = d.temporal(p.expression).kind
        else {
            panic!()
        };
        assert!(
            matches!(d.timing(timing).kind, TimingControlKind::SignalEvent {edge:e,..} if e == edge)
        );
        if name == "B" {
            let TemporalExprKind::SequenceWithMatch {
                sequence,
                repetition: Some(rep),
                ref match_items,
            } = d.temporal(expression).kind
            else {
                panic!()
            };
            assert!(match_items.is_empty());
            assert_eq!(rep.kind, RepetitionKind::Consecutive);
            assert_eq!(rep.range, CycleRange::new(2, Some(3)).unwrap());
            expression = sequence;
        }
        let TemporalExprKind::SequenceConcat(elements) = &d.temporal(expression).kind else {
            panic!()
        };
        let values: Vec<_> = elements
            .iter()
            .map(|e| {
                let TemporalExprKind::Simple {
                    expression,
                    repetition: None,
                } = d.temporal(e.sequence).kind
                else {
                    panic!()
                };
                let ExprKind::Signal(id) = d.expression(expression).kind else {
                    panic!()
                };
                (d.signal(id).name.as_str(), e.delay)
            })
            .collect();
        assert_eq!(
            values,
            [
                (actuals[0], CycleRange::new(0, Some(0)).unwrap()),
                (actuals[1], CycleRange::new(2, Some(2)).unwrap())
            ]
        );
    }
}

#[test]
fn an_unused_sequence_is_inert_but_an_instance_cannot_drop_attempt_local_state() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dut.sv");
    let mut request = fixture("dut");
    request.source_files = vec![path.to_string_lossy().into_owned()];
    for (operand, should_pass) in [("a", true), ("captured", false)] {
        std::fs::write(
            &path,
            format!(
                "module dut(input bit clk, a);
            sequence captured; bit tmp; (1, tmp = a) ##1 tmp; endsequence
            A: assert property (@(posedge clk) {operand}); endmodule"
            ),
        )
        .unwrap();
        let result = lower(&request);
        if should_pass {
            result.unwrap();
        } else {
            let error = result.unwrap_err().to_string();
            assert!(
                error.contains("assertion instance with local state"),
                "{error}"
            );
        }
    }
}

fn sample_event(design: &Design, expression: ExprId) -> (EdgeKind, SignalId) {
    let clock = match &design.expression(expression).kind {
        ExprKind::SampledValue(
            SampledValueExpr::Past { clock, .. } | SampledValueExpr::ValueChange { clock, .. },
        ) => *clock,
        other => panic!("expected a clocked sampled-value call, got {other:?}"),
    };
    let SamplingClock::Resolved(clock) = clock;
    let TimingControlKind::SignalEvent {
        edge, expression, ..
    } = design.timing(clock).kind
    else {
        panic!("expected a signal clock")
    };
    let ExprKind::Signal(signal) = design.expression(expression).kind else {
        panic!("expected a clock signal")
    };
    (edge, signal)
}

fn diagnostic_arguments(design: &Design, statement: StatementId) -> &[ExprId] {
    match design.statement(statement) {
        Statement::Block { statements, .. } if statements.len() == 1 => {
            diagnostic_arguments(design, statements[0])
        }
        Statement::Expression(id) => match &design.expression(*id).kind {
            ExprKind::DiagnosticCall { arguments, .. } => arguments,
            other => panic!("expected a diagnostic, got {other:?}"),
        },
        other => panic!("expected a diagnostic action, got {other:?}"),
    }
}

#[test]
fn sampling_contexts_preserve_action_clocks_and_unsampled_reads() {
    let lowered = lower(&fixture("sampling_contexts")).unwrap();
    let d = &lowered.design;
    let clk = d.signals().iter().find(|s| s.name == "clk").unwrap().id;
    let other = d
        .signals()
        .iter()
        .find(|s| s.name == "other_clk")
        .unwrap()
        .id;
    let a = d.signals().iter().find(|s| s.name == "a").unwrap().id;
    let body = d.properties().iter().find(|p| p.name == "Body_A").unwrap();
    let pass = diagnostic_arguments(d, body.actions.pass.unwrap());
    assert_eq!(sample_event(d, pass[1]), (EdgeKind::PosEdge, clk));
    let failure = d.scopes().iter().find(|s| s.name == "failure").unwrap();
    let args = d
        .expressions
        .iter()
        .find_map(|e| match &e.kind {
            ExprKind::DiagnosticCall {
                kind: DiagnosticBuiltin::Error,
                scope,
                arguments,
            } if *scope == failure.id => Some(arguments),
            _ => None,
        })
        .unwrap();
    assert_eq!(d.expression(args[1]).kind, ExprKind::Signal(a));
    assert!(matches!(d.expression(args[2]).kind,
        ExprKind::SampledValue(SampledValueExpr::Sampled { value })
        if d.expression(value).kind == ExprKind::Signal(a)));
    for &arg in &args[3..8] {
        assert_eq!(sample_event(d, arg), (EdgeKind::PosEdge, clk));
    }
    assert_eq!(sample_event(d, args[8]), (EdgeKind::NegEdge, other));
    let local = d.variables().iter().find(|v| v.name == "previous").unwrap();
    assert_eq!(
        sample_event(d, local.initializer.unwrap()),
        (EdgeKind::PosEdge, clk)
    );
    let index = d
        .expressions
        .iter()
        .find_map(|e| match &e.kind {
            ExprKind::Assignment(AssignmentExpr {
                target: LValue::ElementSelect { index, .. },
                ..
            }) => Some(*index),
            _ => None,
        })
        .unwrap();
    assert_eq!(sample_event(d, index), (EdgeKind::PosEdge, clk));
    let disabled = d
        .properties()
        .iter()
        .find(|p| p.name == "Disable_A")
        .unwrap();
    let TemporalExprKind::Clocking { expression, .. } = d.temporal(disabled.expression).kind else {
        panic!()
    };
    let TemporalExprKind::DisableIff { condition, .. } = d.temporal(expression).kind else {
        panic!()
    };
    let ExprKind::Binary { left, right, .. } = d.expression(condition).kind else {
        panic!()
    };
    assert_eq!(sample_event(d, left), (EdgeKind::NegEdge, other));
    assert!(matches!(
        d.expression(right).kind,
        ExprKind::SampledValue(SampledValueExpr::Sampled { .. })
    ));
    let event = d.properties().iter().find(|p| p.name == "Clock_A").unwrap();
    let TemporalExprKind::Clocking { timing, .. } = d.temporal(event.expression).kind else {
        panic!()
    };
    let TimingControlKind::SignalEvent { iff: Some(iff), .. } = d.timing(timing).kind else {
        panic!()
    };
    assert_eq!(sample_event(d, iff), (EdgeKind::NegEdge, other));
    let actions = d
        .statements
        .iter()
        .find_map(|s| match s {
            Statement::Expect { actions, .. } => Some(actions),
            _ => None,
        })
        .unwrap();
    let pass = diagnostic_arguments(d, actions.pass.unwrap());
    assert_eq!(sample_event(d, pass[1]), (EdgeKind::PosEdge, clk));
    let fail = diagnostic_arguments(d, actions.fail.unwrap());
    assert!(matches!(
        d.expression(fail[1]).kind,
        ExprKind::SampledValue(SampledValueExpr::Sampled { .. })
    ));
    assert_eq!(sample_event(d, fail[2]), (EdgeKind::PosEdge, clk));
}

#[test]
fn disable_conditions_and_clock_expressions_cannot_inherit_property_clocks() {
    for top in ["sampling_invalid_disable", "sampling_invalid_event"] {
        let mut request = fixture("sampling_invalid");
        request.top_modules = vec![top.into()];
        let compiled = vigil::ffi::compile(&request).unwrap();
        assert!(!compiled.ok, "analysis accepted {top}");
        let error = lower(&request).unwrap_err().to_string();
        assert!(error.contains("clock"), "{error}");
    }
}

#[test]
fn analysis_errors_block_both_compilation_and_lowering() {
    for (top, message) in [
        ("analysis_always", "does not advance time"),
        ("analysis_uwire", "driver"),
        ("analysis_clock", "clock"),
    ] {
        let mut request = fixture("analysis_boundaries");
        request.top_modules = vec![top.into()];
        let compiled = vigil::ffi::compile(&request).unwrap();
        let diagnostics = compiled.diagnostics.join("\n");
        assert!(!compiled.ok, "analysis accepted {top}");
        assert!(diagnostics.contains(message), "{diagnostics}");
        assert!(diagnostics.contains("error:"), "{diagnostics}");
        assert!(
            diagnostics.contains("analysis_boundaries.sv:"),
            "{diagnostics}"
        );
        assert!(lower(&request).is_err(), "lowering accepted {top}");
    }
    let mut request = fixture("analysis_boundaries");
    request.top_modules = vec!["analysis_clock_explicit".into()];
    lower(&request).expect("an explicit disable-condition sampling clock is legal");
}

#[test]
fn embedded_nul_is_rejected_in_every_request_field() {
    for field in [
        "source_files",
        "include_dirs",
        "defines",
        "top_modules",
        "parameters",
    ] {
        let mut request = fixture("lowering_structure");
        match field {
            "source_files" => request.source_files[0].push_str("\0ignored"),
            "include_dirs" => request.include_dirs.push(".\0ignored".into()),
            "defines" => request.defines.push("W=8\0ignored".into()),
            "top_modules" => request.top_modules[0].push_str("\0ignored"),
            "parameters" => request.parameters.push("W=8\0ignored".into()),
            _ => unreachable!(),
        }
        let error = vigil::ffi::compile(&request)
            .err()
            .expect("compile accepted NUL")
            .to_string();
        assert!(
            error.contains(field) && error.contains("embedded NUL"),
            "{error}"
        );
        let error = lower(&request).unwrap_err().to_string();
        assert!(
            error.contains(field) && error.contains("embedded NUL"),
            "{error}"
        );
    }
}

#[test]
fn lowering_rejects_unsupported_active_nodes_without_returning_a_partial_design() {
    for (top, expected) in [
        ("lowering_random", "$random"),
        ("lowering_task", "ordinary user functions"),
    ] {
        let mut request = fixture("lowering_boundaries");
        request.top_modules = vec![top.into()];
        let compiled = vigil::ffi::compile(&request).unwrap();
        assert!(compiled.ok, "{top}: {:?}", compiled.diagnostics);
        let error = lower(&request).unwrap_err().to_string();
        assert!(error.contains(expected), "{top}: {error}");
    }
    let mut request = fixture("lowering_boundaries");
    request.top_modules = vec!["lowering_inactive".into()];
    lower(&request).expect("uninstantiated generate bodies must not enter VIR");
}

#[test]
fn lowering_retains_four_state_types_streaming_and_sampling_structure() {
    let lowered = lower(&fixture("lowering_structure")).unwrap();
    let d = &lowered.design;
    let data = d.signals().iter().find(|s| s.name == "data").unwrap();
    assert!(
        matches!(&data.ty, VirType::PackedArray { signed: true, range, .. }
        if *range == IndexRange { left: 8, right: 1 })
    );
    let marker = d.signals().iter().find(|s| s.name == "marker").unwrap();
    let SignalStorage::Variable {
        initializer: Some(initializer),
        ..
    } = marker.storage
    else {
        panic!("missing declaration initializer")
    };
    let ExprKind::Constant(bits) = &d.expression(initializer).kind else {
        panic!("missing four-state initializer")
    };
    assert_eq!(bits.width.get(), 70);
    assert_eq!(bits.value, vec![0xedcba98765432104, 0xf]);
    assert_eq!(bits.x_mask, vec![1, 0x20]);
    assert_eq!(bits.z_mask, vec![8, 0x10]);
    let instance = d.instance(d.top_instances().next().unwrap());
    let lut = instance
        .parameters
        .iter()
        .find(|p| p.name == "LUT")
        .unwrap();
    let ParameterValue::Value(lut) = lut.value else {
        panic!("missing LUT value")
    };
    assert!(
        matches!(&d.expression(lut).ty, VirType::FixedArray { range, .. }
        if *range == IndexRange { left: 2, right: 0 })
    );
    let ExprKind::ArrayConstant(elements) = &d.expression(lut).kind else {
        panic!("missing LUT elements")
    };
    let actual: Vec<_> = elements
        .iter()
        .map(|&id| match &d.expression(id).kind {
            ExprKind::Constant(value) => value.value[0],
            _ => panic!("nonconstant LUT"),
        })
        .collect();
    assert_eq!(actual, vec![0x12, 0x34, 0x56]);
    assert!(d.expressions.iter().any(|e| matches!(
        e.kind,
        ExprKind::Binary {
            op: BinaryOp::ArithmeticShiftRight,
            ..
        }
    ) && matches!(
        e.ty,
        VirType::Integral { signed: true, .. } | VirType::PackedArray { signed: true, .. }
    )));
    assert!(
        d.expressions
            .iter()
            .any(|e| matches!(&e.kind, ExprKind::StreamingConcat(s)
        if s.direction == StreamingDirection::RightToLeft && s.slice_size == 4))
    );
    assert!(d.expressions.iter().any(|e| matches!(&e.kind, ExprKind::StreamingConcat(s)
        if s.direction == StreamingDirection::LeftToRight && s.streams.iter().any(|part| part.with.is_some()))));
    assert!(d.expressions.iter().any(|e| matches!(
        &e.kind,
        ExprKind::SampledValue(SampledValueExpr::Past {
            ticks: Some(_),
            gate: Some(_),
            clock: SamplingClock::Resolved(_),
            ..
        })
    )));
    assert!(
        d.expressions
            .iter()
            .any(|e| matches!(e.kind, ExprKind::Time { unit_exponent: -11 }))
    );
    let past = d.properties().iter().find(|p| p.name == "Past_A").unwrap();
    let TemporalExprKind::Clocking {
        expression: disabled,
        ..
    } = d.temporal(past.expression).kind
    else {
        panic!("lost assertion clock")
    };
    let TemporalExprKind::DisableIff {
        expression: implication,
        ..
    } = d.temporal(disabled).kind
    else {
        panic!("lost disable iff")
    };
    assert!(matches!(
        d.temporal(implication).kind,
        TemporalExprKind::Binary {
            op: BinaryTemporalOp::NonOverlappedImplication,
            ..
        }
    ));
    assert!(d.statements.iter().any(|s| matches!(
        s,
        Statement::Case {
            condition: CaseCondition::WildcardJustZ,
            check: UniquePriorityCheck::Unique,
            ..
        }
    )));
    let function = d.functions().iter().find(|f| f.name == "step").unwrap();
    let compound = d
        .expressions
        .iter()
        .find_map(|e| match &e.kind {
            ExprKind::Assignment(a) if a.compound => Some(a),
            _ => None,
        })
        .unwrap();
    let mut rhs = compound.value;
    while let ExprKind::Cast { value, .. } = d.expression(rhs).kind {
        rhs = value;
    }
    assert!(matches!(
        d.expression(rhs).kind,
        ExprKind::Binary {
            op: BinaryOp::BitXor,
            ..
        }
    ));
    let active = d.signals().iter().find(|s| s.name == "active").unwrap();
    assert_eq!(active.storage, SignalStorage::Net(NetKind::Wire));
    assert!(d.continuous_assignments().iter().any(
        |driver| matches!(&d.expression(driver.assignment).kind, ExprKind::Assignment(a)
            if a.target == LValue::Signal(active.id))
    ));
    assert!(
        !d.processes()
            .iter()
            .any(|p| p.direct_writes(d).contains(&marker.id)),
        "a declaration initializer must not become a procedural assignment"
    );
    let clk = d.signals().iter().find(|s| s.name == "clk").unwrap().id;
    let reset = d.signals().iter().find(|s| s.name == "rst_n").unwrap().id;
    assert!(
        d.timings.iter().any(|timing| {
            let TimingControlKind::EventList(events) = &timing.kind else {
                return false;
            };
            let expected = [(EdgeKind::PosEdge, clk), (EdgeKind::NegEdge, reset)];
            events.len() == expected.len()
                && events.iter().zip(expected).all(|(&event, (edge, signal))| {
                    matches!(d.timing(event).kind,
                TimingControlKind::SignalEvent { edge: actual, expression, iff: None }
                if actual == edge && d.expression(expression).kind == ExprKind::Signal(signal))
                })
        }),
        "clock and asynchronous-reset events must remain distinct"
    );
    let writes = d
        .processes()
        .iter()
        .find(|p| p.kind == ProcessKind::AlwaysFF)
        .unwrap()
        .direct_writes(d);
    let q = d.signals().iter().find(|s| s.name == "q").unwrap();
    assert_eq!(writes, vec![q.id]);
    assert!(
        d.variables()
            .iter()
            .any(|v| v.name == "result" && v.scope == function.scope)
    );
    assert!(
        lowered
            .source_files
            .iter()
            .any(|path| path.ends_with("lowering_structure.sv"))
    );
}

#[test]
fn lfsr_preserves_specialization_assertions_and_function_bodies() {
    for width in [8, 32] {
        let lowered = lower(&lfsr_request(width)).unwrap();
        let design = lowered.design;
        let top = design.top_instances().next().unwrap();
        let members: Vec<_> = design.instance_members(top).collect();
        for property in design.properties() {
            assert!(
                members.contains(&ScopeMember::Property(property.id)),
                "static assertion {} is missing from instance traversal",
                property.name
            );
        }
        let state = design
            .signals()
            .iter()
            .find(|s| s.name == "lfsr_q")
            .unwrap();
        assert!(
            matches!(&state.ty, VirType::PackedArray { range, .. } if range.left == width as i32 - 1 && range.right == 0)
        );
        assert!(matches!(
            state.storage,
            SignalStorage::Variable {
                initializer: None,
                ..
            }
        ));
        let function = design
            .functions()
            .iter()
            .find(|f| f.name == "compute_next_state")
            .unwrap();
        assert!(function.body.is_some());
        assert!(design.expressions.iter().any(|e| matches!(
            &e.kind,
            ExprKind::Assignment(AssignmentExpr { compound: true, .. })
        )));
        assert!(
            design.expressions.iter().any(
                |e| matches!(e.kind, ExprKind::Call { function: id, .. } if id == function.id)
            )
        );
        assert!(
            design
                .properties()
                .iter()
                .any(|p| p.name == "ReturnToOne_A")
        );
        assert!(design.temporals.iter().any(|t| matches!(
            t.kind,
            TemporalExprKind::Unary {
                op: UnaryTemporalOp::SEventually,
                ..
            }
        )));
        assert!(design.expressions.iter().any(|e| matches!(
            &e.kind,
            ExprKind::SampledValue(SampledValueExpr::Past {
                clock: SamplingClock::Resolved(_),
                ..
            })
        )));
        assert!(design.properties().iter().any(|p| p.actions.fail.is_some()));
        assert!(design.expressions.iter().any(|e| matches!(
            e.kind,
            ExprKind::DiagnosticCall {
                kind: DiagnosticBuiltin::Error,
                ..
            }
        )));
        assert!(design.processes().iter().any(
            |p| p.kind == ProcessKind::AlwaysFF && p.direct_writes(&design).contains(&state.id)
        ));
    }
}
