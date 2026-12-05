# H29 — AXI granular burst fragmentation

The DUT is the real AX-channel submodule, not the whole AXI bridge. Its ID queue, per-transaction counters, AR payload and sideband response-count interface are present. The original ID-queue validity assumption is retained. The only added premise is fair downstream readiness. After accepting an aligned, modifiable 16-beat INCR from 0x1000 with ID 1, the last sub-burst must transfer with the computed address and length. Increase `MaxTxns`, or choose `FragmentBeats` from 1, 2, 4, 8. This does not claim B/R reassembly.

**Non-vacuity.** The controller accepts the burst at 15 ns. With alternating backpressure the witness checks all eight two-beat fragments in order, ending at address 0x1038. `witness.sv` is a separate, finite simulation at the manifest parameter values. It is not part of the proof environment.

**Validation.** `--describe-logic`: 5 target-domain APs, 0 other-clock APs. Universal abstraction: initial domain SAT, initial and T0 successor coverage UNSAT (`Proven`). This is not a liveness proof.

Both Vigil checks also passed at `MaxTxns=8`, `FragmentBeats=4` (other parameters unchanged). The finite witness is for the default configuration.

## Replay

From this directory, with `vigil` and `verilator` on PATH and the Vigil solver environment configured:

```sh
(set -eu
 tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
 cat >"$tmp/universal.sva" <<'SVA'
(* vig_scope="ax_fragment_env", vig_target="final_fragment_transfers" *)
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
