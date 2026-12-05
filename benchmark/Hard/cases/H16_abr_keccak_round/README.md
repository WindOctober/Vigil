# H16_abr_keccak_round: Leave the masked Keccak entropy stall

The property declaration and assertion are copied from `fv_abr_keccak_round_top.sv:495–500`; the monitor binds the original phase predicate and cancels on `!rst_b || zeroize`. Only the recurring external entropy premise is needed; no constraint on the next state, operation start or completion. Uses the actual two-share datapath and generic primitives.

**Non-vacuity.** Hold `run_i=masked_i=1`, `clear_i=9`, `zeroize=rand_early_i=rand_valid_i=0` through POR and three further clock cycles. At their end the RTL is in Phase1 with cancellation false. Releasing entropy afterwards is a fair continuation.

**Result.** Liveness **proved**. Replay with `vigil --case vigil.toml --check-reduction reduction.json --check-proof proof.sva`. The independent reduction and two-node RTL graph give `property_proved: true`, `property_refuted: false`.

Validated with the release Vigil binary: `--describe-logic` returned 3 target-domain APs, 0 cross-clock temporal domain(s), 0 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="abr_keccak_round.m", vig_target="assert_keccak_round_phase1_eventually_left" *) module coverage;
(* vig_node, vig_initial *) property U; 1'b1; endproperty
(* vig_edge, vig_from="U", vig_to="U" *) property UU; 1'b1; endproperty
endmodule
SV
vigil --case vigil.toml --output-dir "$D/base" --verify-abstraction --certificate "$D/U.sva"
mkdir "$D/trigger"; cp -R . "$D/trigger/"
sed '/^\[initialization\]/,$d' vigil.toml > "$D/trigger/vigil.toml"
cat checks/trigger-init.toml.fragment >> "$D/trigger/vigil.toml"
vigil --case "$D/trigger/vigil.toml" --output-dir "$D/witness" --verify-abstraction --certificate "$D/U.sva"
```

**Provenance.** `sources.tsv` covers every file under `upstream/` (including headers and noncompiled references). Pins:

- `chipsalliance/adams-bridge`: `1152f4f4e05b2f905d7b3d2486ee63178118a3d2`
