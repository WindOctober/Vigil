# Caliptra ECC Formal Suite

## Provenance

- Upstream: <https://github.com/chipsalliance/caliptra-rtl>
- Pinned commit: `ecbfb6c847829438814b7f68cda1c0ba01d5e022`
- License: Apache-2.0; see `upstream/LICENSE`.
- Public proof report:
  `upstream/src/ecc/formal/fv_ecc_block_overview.pdf`.

`upstream/` retains 25 SystemVerilog files: the three selected DUTs, five
liveness property/constraint files, and their transitive in-snapshot RTL and
package dependencies. It also retains the formal compile configuration and
public proof report. Unselected safety checkers, coverpoints, top-level ECC
integration, generated register artifacts, simulation, and UVM material are
excluded.

## Vigil Scope

The liveness inventory is restricted to assertion instances whose property
body contains `s_eventually` in these checker modules:

- `fv_ecc_dsa_ctrl.sv`: 12 assertion instances;
- `fv_ecc_pm_ctrl_abstract.sv`: 13 assertion instances;
- `fv_ecc_hmac_drbg_interface.sv`: 1 assertion instance.

The public PDF reports 3 block-level proofs as holding and 23 as not
converging. A `No Convergence` entry is not a counterexample and is not a
negative benchmark result; it means the published formal run did not finish
the proof. The per-property mapping is generated in
`../manifests/caliptra-ecc.csv`.

The public material describes how the commercial formal tasks were assembled,
including cuts and reduced configurations, but does not provide a complete
machine-runnable JasperGold or VC Formal project. Vigil therefore preserves
the public status as a comparison oracle without claiming open-tool or
standalone snapshot reproducibility of that commercial flow.
In particular, the focused upstream artifact does not include integration
headers such as `kv_macros.svh` and `caliptra_prim_assert.sv`.

Run a frontend check for one case with:

```bash
python3 ../tools/check_case.py caliptra-ecc.ecc-hmac-drbg-interface.ready_liveliness_a
```
