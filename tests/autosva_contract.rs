//! Downstream readiness is an environment premise, not a FIFO guarantee.
use std::path::Path;
use vigil::case::{Case, Targets};
use vigil::vir::PropertyKind;

#[test]
fn fifo_targets_retain_upstream_downstream_fairness() {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("benchmark/Liveness/cases");
    for (id, label) in [
        ("LIV-000351", "as__fifo_transid_eventual_response"),
        ("LIV-000352", "as__fifo_transid_hsk_or_drop"),
    ] {
        let case = Case::read(&cases.join(id).join("vigil.toml")).unwrap();
        assert!(matches!(&case.targets, Targets::Named(names) if names == &[label]));
        let task = case.task(label.into()).unwrap();
        let description = task.describe();
        let design = &description.baseline.design.design;
        let contract = description.baseline.graph.contract();
        let target = design.property(contract.target.unwrap());
        assert_eq!((&*target.name, target.kind), (label, PropertyKind::Assert));
        assert!(contract.temporal.iter().any(|&id| {
            let p = design.property(id);
            p.name == "am__fifo_fairness" && p.kind == PropertyKind::Assume
        }));
    }
}
