# H22_bedrock_burst_mux: Serve contender 2 through a burst lock

For every lane, a stalled offer holds valid/last/data; after an accepted non-final beat the peer eventually **offers**, rather than wins, a final beat. The sink is recurrently ready. The target needs a real lane-2 handshake; a grant to any other lane does not suffice.

**Non-vacuity.** With pop ready, lane 0 issues a non-final beat. While lane 0 retains the lock, assert lane 2 valid: SAT with `!push_ready[2]`. To continue fairly let lane 0 offer its tail, keep lane 2 stable until accepted, then finish its burst.

**Result.** Protocol-authored. Keep `NumFlows >= 3` when testing lane 2. Width adds payload state; flow count adds arbitration state.

Validated with the release Vigil binary: `--describe-logic` returned 19 target-domain APs, 0 cross-clock temporal domain(s), 0 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="br_flow_burst_mux_lru_stable.m", vig_target="serve_lane_2" *) module coverage;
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

- `xlsynth/bedrock-rtl`: `8722efd5c86394a341b102381c4397dcb1fe189f`
