# Vigil Benchmark Index

## Liveness

`Liveness/` contains source-focused snapshots of upstream liveness suites,
organized into source and conformance tracks:

- NeuralMC: source SystemVerilog and external source-level LTL; generated
  SMV/AIG derivatives and bundled comparison tools are excluded.
- BedRock-RTL: source RTL and native SVA FPV monitors.
- AutoSVA: generated transaction-liveness monitors, retained as staging.
- Caliptra ECC: native SVA with published converged and non-converged proofs.
- AutoSVA CVA6: the real annotated processor RTL used by the AutoSVA study.
- OpenTitan FPV: production source SVA and commercial formal configurations.
- AVR liveness: legacy source examples with explicit normalized checkers.
- SymbiYosys: the official open liveness flow and conformance examples.

Start with `Liveness/README.md`; exact versions are pinned in
`Liveness/sources.lock.json`, retained paths in `Liveness/snapshot.lock.json`,
exact large-suite file closures in `Liveness/source-closure.lock.json`, and
canonical counts in `Liveness/cases/stats.json`.
