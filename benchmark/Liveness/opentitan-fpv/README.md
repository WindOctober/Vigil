# OpenTitan Formal Benchmarks

Upstream: <https://github.com/lowRISC/opentitan>, revision
`a78922f14a8cc20c7ee569f322a04626f2ac6127` (`Earlgrey-PROD-M6`).
See `upstream/LICENSE` and `../source-closure.lock.json`.

The focused upstream snapshot supplies 20 assertion targets. Two additional
descriptors select the local PPC arbiter variant and LFSR recurrence property.
Their compilation inputs are recorded in `../cases/LIV-*/case.json`;
assumptions remain in the source monitors. Unresolved upstream integration
requirements prevent execution. Formal cores select their real testbench top,
not an assertion module with unconstrained DUT outputs.

`compile-support/local/` contains the auxiliary modules required by the local
PPC variant. Their revisions and hashes are recorded in `../sources.lock.json`.
For 391–399 and 402–403, the source sets follow the Earlgrey
`top_earlgrey_fpv_prim_cfgs.hjson` jobs. The generic primitives in
`compile-support/fusesoc/` are upstream generator outputs, not stubs. They
were generated from the pinned tree with its `ot-0.5.dev0` FuseSoC,
`v0.4.0` Edalize and `PYTHONHASHSEED=0`:

```sh
fusesoc --cores-root=. run --flag=fileset_ip --tool=icarus --target=formal --setup <core>
```

The original bind modules are not instantiated under the explicit testbench
tops. The adapters in `normalized/` bind the original checkers directly; for
the three RX/TX benches, a pass-through wrapper supplies the instance name
(`*_fpv`) used by the checker's upward references. Neither the DUT nor its
properties are rewritten. The startup sequence samples active-low reset;
the running environment keeps it released. The timer's upstream after-load
script disables two coverage queries, not target assertions. Case 402 stays
blocked: its source disables the receiver assertion when `rst_ni` is **high**.

Cases 404–410 select library properties without a specific enclosing design.
The CDC properties need the instance's two clock/reset environments; the
TL-UL checker needs a concrete Device endpoint, not free responses.

The upstream JasperGold and VC Formal drivers require commercial installations.
The snapshot does not provide per-property proof logs; configured tasks are not
reported as proven. The local LFSR recurrence experiment uses
the `FORMAL_LFSR_RETURN` block in `local/prim_lfsr.sv` as its running-phase environment.
`LIV-000422` explicitly requests an active-low `rst_ni` startup pulse and release;
the RTL reset branch establishes the seed without an added declaration initializer.

```sh
python3 benchmark/Liveness/tools/check_case.py --list opentitan-fpv
```
