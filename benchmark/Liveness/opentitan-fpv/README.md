# OpenTitan Source FPV Liveness Suite

## Provenance

- Upstream: <https://github.com/lowRISC/opentitan>
- Pinned production tag: `Earlgrey-PROD-M6`
- Pinned commit: `a78922f14a8cc20c7ee569f322a04626f2ac6127`
- License: Apache-2.0; see `upstream/LICENSE`.

The vendored snapshot contains 46 selected/transitive SystemVerilog files,
eight referenced FuseSoC core files, the generic JasperGold/VC Formal drivers,
and license/provenance material (69 files total). Unrelated prim, RAM, crypto,
DV, lint, documentation, and SoC RTL are excluded. The exact list is locked in
`../source-closure.lock.json`.

## Vigil Scope

The inventory contains 21 active unbounded temporal constructs in 9 source
files: 20 assertions and one fairness assumption. They cover alert and
escalation handshakes, FSM return-to-idle, arbiter starvation, CDC progress,
TL-UL error responses, and escalation reaching its terminal state.

Commented assertions and KMAC DV coverage-only assertions are not benchmark
cases. The exact property labels, roles, source lines, and available FuseSoC
cores are listed in `../manifests/opentitan-fpv.csv`.

The source includes the generic formal drivers under
`upstream/hw/formal/tools/{jaspergold,vcformal}`. Those flows require the
corresponding commercial installation and license. OpenTitan does not publish
per-property proof-result logs in this snapshot, so the manifest uses
`configured_no_public_result` rather than assuming that every task passed.

The selected core files are retained as upstream build provenance, not as a
claim that this focused copy is a standalone FuseSoC workspace. VIP properties
use hierarchical FPV-testbench references, and TL-UL relies on generated
monorepo inputs such as `top_pkg` and technology-specific primitives.

Run a frontend check for one case with:

```bash
python3 ../tools/check_case.py opentitan-fpv.alert_handler_esc_timer.TerminalState_A
```
