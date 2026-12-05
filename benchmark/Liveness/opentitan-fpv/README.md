# OpenTitan Formal Benchmarks

Upstream: <https://github.com/lowRISC/opentitan>, revision
`a78922f14a8cc20c7ee569f322a04626f2ac6127` (`Earlgrey-PROD-M6`).
See `upstream/LICENSE` and `../source-closure.lock.json`.

The suite selects 19 assertion targets from the focused upstream snapshot. Two additional
descriptors select the local PPC arbiter variant and LFSR recurrence property.
Their compilation inputs are recorded in `../cases/LIV-*/vigil.toml`;
assumptions remain in the source monitors. Unresolved upstream integration
requirements prevent execution. Formal cores select their real testbench top,
not an assertion module with unconstrained DUT outputs.

`compile-support/local/` contains the auxiliary modules required by the local
PPC variant. Their revisions and hashes are recorded in `../sources.lock.json`.
For 391–399 and 403, the source sets follow the Earlgrey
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
script disables two coverage queries, not target assertions. The escalation
receiver's `FsmLivenessReceiver_A` is excluded: its disable condition remains
true after reset release (`rst_ni == 1`).

Cases 404–406 use the `sysrst_ctrl_sva:formal` DUT. Their CDC instance is
`sysrst_ctrl.u_reg.u_wkup_status_cdc`; `DstWrReq` comes from RTL, not a top
parameter. Case 404 needs a hierarchical target because other registers carry
the same assertion label. Cases 407–410 use `uart_sva:formal` and check error
responses on `uart.tlul_assert_device.gen_device`, driven by the actual UART.
Both jobs retain the Device and CSR checker binds; the latter's source-ID
assumptions are part of the environment. To regenerate each CSR checker from
the pinned checkout: `util/regtool.py -f -t <output-dir> hw/ip/<ip>/data/<ip>.hjson`.

The descriptors record a local reset pulse; the Jasper driver specifies reset
conditions, not that exact sequence. All seven set `change_phase: 0`; the falling-edge TL
assumptions constrain their own steps, not the target's rising-edge word.
UART contexts can be prepared. For `sysrst_ctrl`, transition construction still
rejects the storage-derived `negedge effective_rst_n` in `prim_pulse_sync`;
it cannot be modeled as an external clock or reset.

The upstream JasperGold and VC Formal drivers require commercial installations.
The snapshot does not provide per-property proof logs; configured tasks are not
reported as proven. The local LFSR recurrence experiment uses
the `FORMAL_LFSR_RETURN` block in `local/prim_lfsr.sv` as its running-phase environment.
`LIV-000422` explicitly requests an active-low `rst_ni` startup pulse and release;
the RTL reset branch establishes the seed without an added declaration initializer.

```sh
python3 benchmark/Liveness/tools/check_case.py --list opentitan-fpv
```
