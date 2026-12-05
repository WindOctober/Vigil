# H28 — AXI-Stream tagged tail through a pipelined FIFO

A tagged all-ones tail accepted at ingress must transfer at egress, not just become visible. The five pipeline stages carry data and ready information; the output FIFO absorbs traffic in flight under backpressure. Only the sink is fair. The tag is a data class, not a unique transaction counter. Scale `LENGTH` (positive for this benchmark), `DATA_WIDTH`, and `ID_WIDTH` with ID transport enabled.

**Non-vacuity.** Two consecutive beats enter; the watched tail handshakes at 75 ns. After a sink stall, the matching ID, TLAST and data handshake at 215 ns. `witness.sv` is a separate, finite simulation at the manifest parameter values. It is not part of the proof environment.

**Validation.** `--describe-logic`: 3 target-domain APs, 0 other-clock APs. Universal abstraction: initial domain SAT, initial and T0 successor coverage UNSAT (`Proven`). This is not a liveness proof.

Both Vigil checks also passed at `LENGTH=8`, `DATA_WIDTH=32` (other parameters unchanged). The finite witness is for the default configuration.

## Replay

From this directory, with `vigil` and `verilator` on PATH and the Vigil solver environment configured:

```sh
(set -eu
 tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
 cat >"$tmp/universal.sva" <<'SVA'
(* vig_scope="axis_pipeline_fifo.progress", vig_target="tagged_tail_drains" *)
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
