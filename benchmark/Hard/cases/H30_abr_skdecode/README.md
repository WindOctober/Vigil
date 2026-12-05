# H30 — ML-DSA secret-key decode phase completion

The real read/write sequencers coordinate the S1, S2 and T0 polynomials. A fresh start must eventually return idle with all three sticky phase flags set. A reset or zeroize cancels the command. The only fairness premises are gaps in the two unpacker valid streams; neither completion nor an internal phase transition is assumed. The default 7/8/256 is the upstream ML-DSA configuration. For synthetic scaling keep `L`, `K` positive and `N` divisible by 8, with `L*N/8`, `K*N/8`, `K*N/4` within the 9-bit counter capacity (at most 512 iterations).

**Non-vacuity.** A fresh enable at 15 ns leaves idle, runs all three phases with varying unpacker valid signals, and returns idle with all done flags at 9995 ns. `witness.sv` is a separate, finite simulation at the manifest parameter values. It is not part of the proof environment.

**Validation.** `--describe-logic`: 4 target-domain APs, 0 other-clock APs. Universal abstraction: initial domain SAT, initial and T0 successor coverage UNSAT (`Proven`). This is not a liveness proof.

Both Vigil checks also passed at `MLDSA_N=128`, `MLDSA_K=4`, `MLDSA_L=4` (other parameters unchanged). The finite witness is for the default configuration.

## Replay

From this directory, with `vigil` and `verilator` on PATH and the Vigil solver environment configured:

```sh
(set -eu
 tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
 cat >"$tmp/universal.sva" <<'SVA'
(* vig_scope="skdecode_ctrl.progress", vig_target="fresh_decode_finishes" *)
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
