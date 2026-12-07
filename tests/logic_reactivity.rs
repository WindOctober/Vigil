use std::process::Command;
use vigil::logic::{
    ltl::{Binary, Ltl},
    reactivity,
};

// Query the independent infinite-word language-equivalence oracle directly.
// The fixtures use only p, q and Boolean constants as leaves.
fn equivalent(a: &Ltl, b: &Ltl) -> bool {
    let syntax = |f: &Ltl| f.to_string().replace("True", "1").replace("False", "0");
    let output =
        Command::new(std::env::var_os("VIGIL_SPOT_BIN").unwrap_or_else(|| "ltlfilt".into()))
            .args(["--count", "-f", &syntax(a), "--equivalent-to", &syntax(b)])
            .output()
            .expect("set VIGIL_SPOT_BIN to Spot's ltlfilt");
    match (output.status.code(), output.stdout.trim_ascii()) {
        (Some(0), b"1") => true,
        (Some(1), b"0") => false,
        _ => panic!("Spot failed: {}", String::from_utf8_lossy(&output.stderr)),
    }
}

#[test]
fn cnf_and_clause_negations_preserve_joint_run_semantics() {
    for text in [
        "(G F p) | (F G q)",
        "((G F p) & (F G q)) | ((G F q) & (F G p))",
        "!((G F p) | (F G q))",
        "G F (p & q)",
        "(G F p) & (G F q)",
        "True",
        "False",
    ] {
        let original: Ltl = text.parse().unwrap();
        let clauses = reactivity::plan(&original).unwrap();
        let conjunction = clauses
            .iter()
            .map(|c| c.formula.clone())
            .reduce(|a, b| Ltl::binary(Binary::And, a, b))
            .unwrap();
        assert!(equivalent(&original, &conjunction), "{text}");
        for c in clauses {
            assert!(
                equivalent(&c.negated().unwrap(), &c.formula.negated()),
                "{text}"
            );
        }
    }
    assert!(!equivalent(
        &"G F (p & q)".parse().unwrap(),
        &"(G F p) & (G F q)".parse().unwrap()
    ));
    for text in ["G F (p & X q)", "G (p -> F q)"] {
        assert!(reactivity::plan(&text.parse().unwrap()).is_err(), "{text}");
    }
}

#[test]
fn shared_streett_and_genuinely_distinct_pairs_remain_bounded() {
    let pairs = |n, common| {
        (0..n)
            .map(|i| format!("(F G r{} | G F w{i})", if common { 0 } else { i }))
            .collect::<Vec<_>>()
            .join(" & ")
            .parse::<Ltl>()
            .unwrap()
    };
    let goal: Ltl = "G F t".parse().unwrap();
    let common = pairs(32, true);
    let clauses = reactivity::plan(&common.clone().implies(goal.clone())).unwrap();
    assert_eq!(clauses.len(), 2);
    let obligations = reactivity::plan_joint(&common, &goal).unwrap();
    assert_eq!(obligations.len(), 1);
    let o = &obligations[0];
    assert_eq!(o.streett.len(), 1);
    assert_eq!(o.streett[0].branches.len(), 2);
    assert_eq!(o.streett[0].branches[1].gf.len(), 32);
    assert_eq!(o.atoms().len(), 34);
    assert!(o.describe().get("formula").is_none());
    let distinct = pairs(20, false);
    assert!(
        reactivity::plan(&distinct.clone().implies(goal.clone()))
            .unwrap_err()
            .contains("4096")
    );
    assert_eq!(
        reactivity::plan_joint(&distinct, &goal).unwrap()[0]
            .streett
            .len(),
        20
    );
}

#[test]
fn boolean_simplifications_preserve_the_language_and_constant_clause() {
    for (source, want) in [
        ("F G p | G F !p", "True"),
        ("(F G p | G F q) & F G p", "F G p"),
        ("F G p | (F G p & G F q)", "F G p"),
        ("(G F p | G F p) & False", "False"),
        ("False | (G F q & True)", "G F q"),
    ] {
        let source: Ltl = source.parse().unwrap();
        let clauses = reactivity::plan(&source).unwrap();
        assert_eq!(clauses.len(), 1);
        assert_eq!(clauses[0].formula, want.parse().unwrap());
        assert!(equivalent(&source, &clauses[0].formula));
    }
    for (a, t) in [("False", "G F p"), ("True", "True")] {
        assert!(
            reactivity::plan_joint(&a.parse().unwrap(), &t.parse().unwrap()).unwrap()[0].vacuous
        );
    }
}
