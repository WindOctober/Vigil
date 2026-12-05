# H26 — TileLink-UL SRAM adapter: invalid opcode receives an error

The target is verbatim `tlul_assert.sv` in Device mode, including its original host premises. LIV-000408 uses the same protocol assertion on a UART, not on this SRAM adapter. The host drains D fairly, and a synchronous SRAM returns a read-valid pulse one cycle after each granted read. Grant, data and transaction timing are otherwise inputs. A malformed accepted request can wait behind earlier FIFO entries. The adapter uses the Earl Grey TL package and the upstream generic buffer cell. Only `tlul_rsp_intg_gen.sv` uses its upstream synthesis view: the omitted vector-sensitive process consists solely of two immediate diagnostic assertions. No source bytes or protocol-checker assertions are changed. Scale `Outstanding`, `SramAw`, and `SramDw` (a supported multiple of TL width).

**Non-vacuity.** An ordinary read goes first; an invalid opcode with a different source ID is accepted at 35 ns while D is stalled. The witness checks that the first response is successful and the second returns the watched source and error at 85 ns. `witness.sv` is a separate, finite simulation at the manifest parameter values. It is not part of the proof environment.

**Validation.** `--describe-logic`: 12 target-domain APs, 0 other-clock APs. Universal abstraction: initial domain SAT, initial and T0 successor coverage UNSAT (`Proven`). This is not a liveness proof.

Both Vigil checks also passed at `SramDw=128`, `Outstanding=6` (other parameters unchanged). The finite witness is for the default configuration.

## Replay

From this directory, with `vigil` and `verilator` on PATH and the Vigil solver environment configured:

```sh
(set -eu
 tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
 cat >"$tmp/universal.sva" <<'SVA'
(* vig_scope="tlul_adapter_sram.checker_i", vig_target="legalAOpcodeErr_A" *)
module Universal;
  (* vig_node, vig_initial *) property All; 1'b1; endproperty
  (* vig_edge, vig_from="All", vig_to="All" *) property Stay; 1'b1; endproperty
endmodule
SVA
 vigil --case vigil.toml --describe-logic --output-dir "$tmp/report"
 vigil --case vigil.toml --verify-abstraction --certificate "$tmp/universal.sva" --output-dir "$tmp/report"
 # Simulate the RTL; the witness uses explicit handshake checks and $fatal, not SVA.
 python3 - "$tmp/rtl.f" <<'PY'
import sys, tomllib
with open("vigil.toml", "rb") as f:
    design = tomllib.load(f)["design"]
with open(sys.argv[1], "w") as f:
    for key, prefix in [("defines", "+define+"), ("include_dirs", "+incdir+"), ("files", "")]:
        for value in design.get(key, []):
            print(prefix + value, file=f)
PY
 verilator --binary --timing --no-assert -Wno-fatal --top-module witness --Mdir "$tmp/sim" -f "$tmp/rtl.f" witness.sv
 "$tmp/sim/Vwitness"
)
```
