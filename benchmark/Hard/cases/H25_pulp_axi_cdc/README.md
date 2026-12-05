# H25 — AXI4 read round trip through asynchronous FIFOs

The unmodified five-channel bridge carries the request and response on different Gray-pointer FIFOs. Source and destination clocks progress with no ratio bound. Only the watched read needs an endpoint response: once its AR transfers at the destination, the subordinate must eventually offer a matching RLAST and hold a stalled R beat. Both consuming ports are fair. This is ID-level progress, not an ordering or one-to-one response proof for repeated ID 1. Increase `LogDepth` (depth is 2**LogDepth) or `SyncStages` (at least 2).

**Non-vacuity.** The source accepts AR at 26 ns, the endpoint receives it and returns data 0xdecafbad, and the source accepts matching RLAST after backpressure at 146 ns. `witness.sv` is a separate, finite simulation at the manifest parameter values. It is not part of the proof environment.

**Validation.** `--describe-logic`: 3 target-domain APs, 5 other-clock APs. Universal abstraction: initial domain SAT, initial and T0 successor coverage UNSAT (`Proven`). This is not a liveness proof.

Both Vigil checks also passed at `LogDepth=3`, `SyncStages=3` (other parameters unchanged). The finite witness is for the default configuration.

## Replay

From this directory, with `vigil` and `verilator` on PATH and the Vigil solver environment configured:

```sh
(set -eu
 tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
 cat >"$tmp/universal.sva" <<'SVA'
(* vig_scope="axi_cdc_env", vig_target="read_round_trip" *)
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
