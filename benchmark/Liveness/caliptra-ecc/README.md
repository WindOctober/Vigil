# Caliptra ECC Formal Benchmarks

Upstream: <https://github.com/chipsalliance/caliptra-rtl>, revision
`ecbfb6c847829438814b7f68cda1c0ba01d5e022`. See `upstream/LICENSE`.

The snapshot retains selected ECC RTL, property modules, compile configuration,
and `upstream/src/ecc/formal/fv_ecc_block_overview.pdf`. Individual descriptors
under `../cases/` select the target assertions. File lists use the selected
DUT's dependencies, including the real HMAC-DRBG and masked SHA-512 RTL where
instantiated; a point-multiplication controller alone does not need them.

The report lists three holding properties and 23 inconclusive properties.
Non-convergence is not a counterexample. The focused snapshot is not a complete
commercial formal project. The current revision has checker/RTL mismatches:

| Cases | Reason verification remains blocked |
| --- | --- |
| 365–376 | The DSA checker and its constraints refer to missing states and hierarchy, including `DSA_NOP` and `kv_read_data_present`. Upstream also distinguishes the main task from cutpoint-based subtasks. |
| 377 | The checker binds `LFSR_INIT_SEED`, no longer a DUT parameter. The documented abstract task cuts internal DRBG signals. |
| 378–390 | The standalone PM checker still connects a three-bit command and `sca_en_i` to a DUT with a four-bit command and no `sca_en_i`. Permissive elaboration silently truncates the command and creates an implicit wire. |

Cases 424–449 select the same labels on the compatible [v1.0 RTL and
checkers](../caliptra-ecc-v1.0/README.md). Cases 365–390 retain their original
revision.

List the maintained tasks from the Vigil repository root:

```sh
python3 benchmark/Liveness/tools/check_case.py --list caliptra-ecc
```
