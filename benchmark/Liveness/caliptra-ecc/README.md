# Caliptra ECC Formal Benchmarks

Upstream: <https://github.com/chipsalliance/caliptra-rtl>, revision
`ecbfb6c847829438814b7f68cda1c0ba01d5e022`. See `upstream/LICENSE`.

The snapshot retains selected ECC RTL, property modules, compile configuration,
and `upstream/src/ecc/formal/fv_ecc_block_overview.pdf`. Individual descriptors
under `../cases/` record the target assertions and published baseline outcomes.

The report lists three holding properties and 23 inconclusive properties.
Non-convergence is not a counterexample. The focused snapshot is not a complete
commercial formal project: integration headers, environment setup, and some
external dependencies are absent. Syntax-only checks of property modules must
not be interpreted as complete design elaboration or proof.

List the maintained tasks from the Vigil repository root:

```sh
python3 benchmark/Liveness/tools/check_case.py --list caliptra-ecc
```
