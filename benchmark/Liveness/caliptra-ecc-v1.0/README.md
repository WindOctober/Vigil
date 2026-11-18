# Caliptra ECC v1.0

Cases 424–449 select the same 26 assertion labels as cases 365–390, on the
official `v1.0` RTL and checkers (`e815e542b60d20c1895d7b1bec215ee092f7c3bd`).
These are revision variants, not 26 additional distinct properties.

| Cases | Top | Configuration |
| --- | --- | --- |
| 424–435 | `ecc_dsa_ctrl` | `TOP`; DSA checker and top-level constraints |
| 436 | `ecc_hmac_drbg_interface` | Interface checker and timing constraints; execution blocked pending internal DRBG cutpoints |
| 437–449 | `ecc_pm_ctrl` | Standalone controller with the abstract PM checker |

Each `.sv` entry point includes its ordered subset of `upstream/src/ecc/config/ecc_top.vf`
and the original property modules in one compilation unit. The 25 unblocked
descriptors use symbolic unspecified storage, including the checker counters
constrained by `$stable`. No reset sequence, permanent reset constraint, or
vendor proof result is imported. The top-level task and the submodule cutpoints
are described in [the upstream instructions](upstream/src/ecc/formal/readme.md).

To distinguish source elaboration from Vigil's property extraction, run from
the Vigil repository:

```sh
python3 benchmark/Liveness/tools/check_case.py LIV-000437 --elaborate
vigil --case benchmark/Liveness/cases/LIV-000437/case.json --describe-logic
```
