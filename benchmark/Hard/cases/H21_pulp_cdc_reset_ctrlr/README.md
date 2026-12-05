# H21_pulp_cdc_reset_ctrlr: A single A clear completes both phases

`reset_ctrlr_case` instantiates the unmodified `cc_cdc_reset_ctrlr`. A source-side one-shot permits an arbitrarily delayed A pulse; no B request and no relaunch in this profile. Clear and isolate acknowledgements on **both** sides are clocked exactly as in the pinned `formal/cc_cdc_reset_ctrlr_properties.sv`. No premise promising a DUT phase, acknowledgement or return to idle.

**Clock contract.** Joint cold POR is asserted and sampled in both domains, then released while both clocks are low. Each POR monitor records a second asynchronous assertion, even between samples; fair local sampling rules out such a warm reset. Only the finite startup aligns clocks. In operation each root progresses independently with no interval, and owned data changes from phase 0.

**Non-vacuity.** From both sides idle after POR, raise `start_i`: `a_clear_i` is high before sampling, neither side isolated. Extra two-clock RTL simulation (periods 10/22) sampled A launch, both local clears and then A de-isolation. The driver can stay idle forever after that pulse with both clocks running.

**Result.** Zero cross-clock **temporal** premises is intended: the B acknowledgement follower is RTL. B still has an epoch step premise and mandatory clock progress. This is not a proof of autonomous clears induced by reset.

Validated with the release Vigil binary: `--describe-logic` returned 4 target-domain APs, 0 cross-clock temporal domain(s), 1 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="reset_ctrlr_case", vig_target="clear_then_resume" *) module coverage;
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
