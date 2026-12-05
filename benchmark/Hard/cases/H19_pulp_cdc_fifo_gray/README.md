# H19_pulp_cdc_fifo_gray: A full Gray FIFO eventually has source space

Trigger is a blocked writer, not a destination pop. Real write/read Gray pointers, synchronizers, storage and output spill stage; only consumer **input** ready recurs on `dst_clk_i`. Backpressured writer holds valid and data.

**Clock contract.** Joint cold POR is asserted and sampled in both domains, then released while both clocks are low. Each POR monitor records a second asynchronous assertion, even between samples; fair local sampling rules out such a warm reset. Only the finite startup aligns clocks. In operation each root progresses independently with no interval, and owned data changes from phase 0.

**Non-vacuity.** Keep the destination clock low for a finite prefix. With valid held, eight source rising edges fill the eight entries. At the final low boundary `src_ready_o=0` with both resets released. Resume both clocks, hold ready high, and keep source data stable through backpressure.

**Result.** No bound on how long either clock can stall in running mode. Coverage is not a property proof.

Validated with the release Vigil binary: `--describe-logic` returned 5 target-domain APs, 1 cross-clock temporal domain(s), 1 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="cc_cdc_fifo_gray.m", vig_target="source_space_returns" *) module coverage;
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

- `pulp-platform/common_cells`: `e73baaec2ca665cd80c3c384e9258e35242b829c`
- `pulp-platform/tech_cells_generic`: `3a3de73632a06826b1bd9c65a0a2e92b32016845`
