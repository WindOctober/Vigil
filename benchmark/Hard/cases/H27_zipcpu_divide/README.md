# H27 — ZipCPU iterative signed/unsigned divider

A write when not busy must eventually produce a *later* valid result. The only running interface premise is the ZipCPU rule forbidding a new divide while busy. Operands, signed mode and idle issue cycles are unrestricted. Use power-of-two `BW` with matching `LGBW=log2(BW)`; the default is 32/5.

**Non-vacuity.** Signed −100 / 7 issues at 15 ns, goes busy and retires with quotient −14 at 365 ns. `witness.sv` is a separate, finite simulation at the manifest parameter values. It is not part of the proof environment.

**Validation.** `--describe-logic`: 4 target-domain APs, 0 other-clock APs. Universal abstraction: initial domain SAT, initial and T0 successor coverage UNSAT (`Proven`). This is not a liveness proof.

Both Vigil checks also passed at `BW=16`, `LGBW=4` (other parameters unchanged). The finite witness is for the default configuration.

## Replay

From this directory, with `vigil` and `verilator` on PATH and the Vigil solver environment configured:

```sh
(set -eu
 tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
 cat >"$tmp/universal.sva" <<'SVA'
(* vig_scope="div.progress", vig_target="divide_retires" *)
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
