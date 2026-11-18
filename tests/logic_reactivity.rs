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
