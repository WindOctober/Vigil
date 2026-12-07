//! End-to-end tests use the same host SVA exporter as a reduction replay.
//! No benchmark directory, generated certificate, or agent session is needed.
use std::{
    collections::BTreeMap,
    fs,
    os::unix::fs::PermissionsExt,
    path::PathBuf,
    time::{Duration, Instant},
};
use vigil::{
    ffi::CompileRequest,
    frontend,
    logic::{
        ltl::{Binary, Ltl, Unary},
        nuxmv::NuXmv,
        reduction::{self, Contract, History, HistoryProposal, Proposal},
        source::SourceContract,
        spot::{Spot, TemporalChecker},
    },
    solver::Status,
    vir::ExprKind,
};

fn nu() -> NuXmv {
    NuXmv {
        executable: std::env::var_os("VIGIL_NUXMV_BIN").unwrap().into(),
        timeout: Duration::from_secs(5),
    }
}
fn ltl(s: &str) -> Ltl {
    s.parse().unwrap()
}
fn exported(body: &str) -> Ltl {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("dut.sv");
    fs::write(&path,format!("module dut(input bit clk,rst,l,a,b,q); P: assert property (@(posedge clk) {body}); endmodule")).unwrap();
    let design = frontend::lower(&CompileRequest {
        source_files: vec![path.display().to_string()],
        top_modules: vec!["dut".into()],
        allow_hierarchical_const: false,
        include_dirs: vec![],
        defines: vec![],
        parameters: vec![],
    })
    .unwrap()
    .design;
    let src = SourceContract::read(&design, design.properties()[0].id).unwrap();
    let mut names = BTreeMap::new();
    for (name, id) in &src.atoms {
        let ExprKind::Signal(id) = design.expression(*id).kind else {
            panic!()
        };
        names.insert(name.clone(), Ltl::Atom(design.signal(id).name.clone()));
    }
    for c in &src.cancellations {
        names.insert(c.disabled.clone(), ltl("d"));
        if let Some(i) = &c.interrupted {
            names.insert(i.clone(), ltl("c"));
        }
    }
    src.contract.target.substitute(&names)
}
fn agree(f: &Ltl, expected: Status) {
    let spot = Spot {
        executable: std::env::var_os("VIGIL_SPOT_BIN").unwrap().into(),
        timeout: Duration::from_secs(5),
    };
    for checker in [&spot as &dyn TemporalChecker, &nu()] {
        assert_eq!(checker.check_sat(f).unwrap(), expected, "{f}");
    }
}
fn compare(source: &Ltl, reference: &str, wrong: &str) {
    for (text, expected) in [(reference, Status::Unsat), (wrong, Status::Sat)] {
        agree(&source.clone().equivalent(ltl(text)).negated(), expected);
    }
}

#[test]
fn operators_constants_and_identifier_hygiene() {
    for (f, status) in [
        ("True", Status::Sat),
        ("False", Status::Unsat),
        ("!(G init <-> !(F !init))", Status::Unsat),
        ("!(X next <-> !X !next)", Status::Unsat),
        ("!((case U mod) <-> !((!case) R (!mod)))", Status::Unsat),
        ("(p0 U h0) & (X (!p0 | !h0))", Status::Sat),
    ] {
        agree(&ltl(f), status);
    }
}
fn all(body: &str, c: bool) -> String {
    format!("G ({}!l | ({body}))", if c { "d | " } else { "" })
}

#[test]
fn sequence_languages_match_spot() {
    for k in 1..=3 {
        for interrupt in [false, true] {
            let disable = if interrupt { "disable iff(rst) " } else { "" };
            let c = if interrupt { "c" } else { "False" };
            // Independent future-word definition for an unbounded leading delay.
            let src = exported(&format!("{disable}l |-> strong(##[{k}:$] b)"));
            let response = |k| all(&format!("{} F b | X F {c}", "X ".repeat(k)), interrupt);
            compare(&src, &response(k), &response(k + 1));
            for binding in ["strong", "weak", "suffix"] {
                for upper in [Some(k), Some(k + 1), None] {
                    let max = upper.map_or_else(|| "$".into(), |v| v.to_string());
                    let runs = format!("a[*{k}:{max}] ##1 b");
                    let seq = if binding == "suffix" {
                        format!("({runs} |-> q)")
                    } else {
                        format!("{binding}({runs})")
                    };
                    let src = exported(&format!("{disable}l |-> {seq}"));
                    let reference = |count| {
                        let suffix = binding == "suffix";
                        let gate = |p: String| {
                            if suffix {
                                format!("(!{c} & ({p}))")
                            } else {
                                format!("({c} | ({p}))")
                            }
                        };
                        let end = if suffix { "(b & !q)" } else { "b" };
                        let mut rest = if upper.is_none() {
                            let mut rest = if suffix {
                                format!("((!{c} & a) U {})", gate(end.into()))
                            } else {
                                format!("(a U {})", gate(end.into()))
                            };
                            if binding == "weak" {
                                rest = format!("({rest} | G a)");
                            }
                            rest
                        } else if upper == Some(k) {
                            gate(end.into())
                        } else {
                            gate(format!("{end} | (a & X {})", gate(end.into())))
                        };
                        for i in 0..count {
                            rest = format!("(a & X ({rest}))");
                            if i + 1 < count {
                                rest = gate(rest);
                            }
                        }
                        if suffix {
                            rest = format!("!{rest}");
                        }
                        all(&rest, interrupt)
                    };
                    compare(&src, &reference(k), &reference(k + 1));
                    // G starts at sample one: launches at sample zero cannot count.
                    compare(
                        &Ltl::unary(Unary::Next, src),
                        &format!("X ({})", reference(k)),
                        &format!("X ({})", reference(k + 1)),
                    );
                }
            }
        }
    }
}

#[test]
fn nested_nullable_wait_weak_is_not_strong() {
    for (binding, rest) in [("weak", "a"), ("strong", "a & X F (c | (b & X (c | q)))")] {
        let src = exported(&format!(
            "disable iff(rst) l |=> {binding}(a ##[1:$] b ##1 q)"
        ));
        compare(
            &src,
            &all(&format!("X (c | ({rest}))"), true),
            &all("X (c | b)", true),
        );
    }
}

fn history(name: &str, initial: bool, update: String) -> HistoryProposal {
    HistoryProposal {
        name: name.into(),
        initial,
        update,
    }
}
fn regression(
    source: Ltl,
    histories: Vec<HistoryProposal>,
    good: &str,
    mutate: impl FnOnce(&mut Proposal),
) {
    let original = Contract {
        assumptions: source,
        target: ltl("True"),
        clock_assumptions: vec![],
    };
    let mut p: Proposal =
        serde_json::from_value(serde_json::json!({"target":"True","assumptions":good})).unwrap();
    p.histories = histories;
    let checker = nu();
    let start = Instant::now();
    reduction::check(&original, &p, &checker).unwrap();
    let elapsed = start.elapsed();
    eprintln!("24-cycle reduction: {elapsed:?}");
    assert!(elapsed < Duration::from_secs(2));
    mutate(&mut p);
    let err = reduction::check(&original, &p, &checker).unwrap_err();
    assert!(err.contains("(Sat)"), "{err}");
}
#[test]
fn ot_sha3pad_delay_24() {
    let source = exported("disable iff(rst) l |-> strong(##[24:$] b)");
    let mut h = vec![];
    for j in 1..24 {
        h.push(history(
            &format!("quiet{j}"),
            true,
            format!(
                "(!(l & !d)) & {}",
                if j == 1 {
                    "True".into()
                } else {
                    format!("quiet{}", j - 1)
                }
            ),
        ));
    }
    h.push(history(
        "pending",
        false,
        "(l & !d) | (pending & !c & !(b & quiet23))".into(),
    ));
    regression(source, h, "G F (!pending | b | c)", |p| {
        let pending = p.histories.last_mut().unwrap();
        pending.update = pending.update.replace("quiet23", "quiet24");
        p.histories
            .push(history("quiet24", true, "quiet23 & !(l & !d)".into()));
    });
}
#[test]
fn abr_sha3pad_fixed_24() {
    let source = exported("disable iff(rst) l |-> weak(a[*11] ##12 b ##1 a)");
    let mut h = vec![history("s1", false, "l & !d".into())];
    for j in 2..24 {
        h.push(history(&format!("s{j}"), false, format!("s{} & !c", j - 1)));
    }
    let early = (1..11)
        .map(|j| format!("s{j}"))
        .collect::<Vec<_>>()
        .join(" | ");
    h.push(history(
        "bad",
        false,
        format!("bad | (l & !d & !a) | (!c & ((({early} | s23) & !a) | (s22 & !b)))"),
    ));
    regression(source, h, "F G !bad", |p| {
        let h = p.histories.last_mut().unwrap();
        h.update = h.update.replace("s22 & !b", "s21 & !b");
    });
}
#[test]
fn fail_closed_and_live_state_only() {
    let mut n = nu();
    for s in ["Y x", "Z x", "x S y"] {
        assert!(n.check_sat(&ltl(s)).is_err());
    }
    let hs = [History {
        name: "init".into(),
        initial: true,
        update: ltl("X b"),
    }];
    assert!(
        n.check_implication(&hs, &ltl("True"), &ltl("init"))
            .is_err()
    );
    assert_eq!(
        n.check_implication(&hs, &ltl("True"), &ltl("False"))
            .unwrap(),
        Status::Sat
    );
    let dup = [
        History {
            name: "dup".into(),
            initial: false,
            update: ltl("a"),
        },
        History {
            name: "dup".into(),
            initial: true,
            update: ltl("b"),
        },
    ];
    assert!(
        n.check_implication(&dup, &ltl("True"), &ltl("False"))
            .is_err()
    );
    n.executable = PathBuf::from("/nonexistent/nuXmv");
    assert!(n.check_sat(&ltl("True")).is_err());
    let tmp = tempfile::tempdir().unwrap();
    n.executable = tmp.path().join("checker");
    std::os::unix::fs::symlink(
        nu().executable.canonicalize().unwrap(),
        tmp.path().join("real"),
    )
    .unwrap();
    let script = |body: &str| {
        fs::write(&n.executable, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&n.executable, fs::Permissions::from_mode(0o700)).unwrap();
    };
    for body in [
        "exit 0",
        "kill -KILL $$",
        "echo '-- specification x is true'; exit 2",
        "echo '-- specification x is true ish'",
        "echo '-- specification !TRUE is false is true'",
        "echo '-- specification x is true'; echo '-- LTL specification y is false'",
    ] {
        script(body);
        assert!(n.check_sat(&ltl("True")).is_err());
    }
    script("exec sleep 10");
    n.timeout = Duration::from_millis(30);
    let start = Instant::now();
    assert_eq!(n.check_sat(&ltl("True")).unwrap(), Status::Timeout);
    assert!(start.elapsed() < Duration::from_secs(1));
    script(
        r#"if grep -qx go script; then exec sleep 10; fi
grep -qx check_ltlspec_ic3 script && exec "$(dirname "$0")/real" "$@""#,
    );
    n.timeout = Duration::from_secs(3);
    assert_eq!(n.check_sat(&ltl("True")).unwrap(), Status::Sat);
}

#[test]
fn weak_possible_timeout_and_mandatory_expansion_cap() {
    let mut n = nu();
    n.timeout = Duration::from_millis(30);
    let disj = (0..30)
        .map(|i| format!("x{i:02}"))
        .collect::<Vec<_>>()
        .join(" | ");
    let hard = ltl(&format!("({disj}) & z & !z"));
    let weak =
        exported("l |-> weak(b[*1:$] ##1 a)").substitute(&BTreeMap::from([("a".into(), hard)]));
    let start = Instant::now();
    assert_eq!(n.check_sat(&weak).unwrap(), Status::Timeout);
    assert!(start.elapsed() < Duration::from_secs(1));

    let mut big = ltl("b");
    for _ in 0..12 {
        big = Ltl::binary(Binary::And, big.clone(), big);
    }
    let huge = Ltl::unary(Unary::Next, exported("l |-> strong(a[*256])"))
        .substitute(&BTreeMap::from([("a".into(), big)]));
    n.timeout = Duration::from_secs(5);
    let err = n.check_sat(&huge).unwrap_err();
    assert!(err.contains("too large"), "{err}");
}
