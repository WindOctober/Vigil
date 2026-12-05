# H17_bedrock_pstatic_fifo: Make an accepted write visible on its logical queue

The pinned basic checker and binding are in `upstream/br/fifo/fpv/br_fifo_shared_pstatic/`. `env.sv` keeps the basic checker through its final `no_deadlock_pop_a` verbatim. Only its independent Jasper payload scoreboard instance is omitted; there is no replacement. The flops binding is compiled unmodified. Keep the upstream stable/in-range watched ID and writer, stable non-overlapping partitions, and recurring **input ready** per queue. The startup predicate `fv_config_error` depends only on the address straps; those straps hold across the reset edge. A separate reset premise follows the upstream Tcl operating epoch. No assumption of output availability.

**Non-vacuity.** Choose partitions [0,3], [4,7], [8,11], [12,15], watched ID 2. First offer to empty FIFO 2 with all sinks stalled: the checker sees its accepted push while `pop_valid[2]` is still low. Continue with the same straps/selector, withdraw valid after acceptance and assert all ready forever.

**Result.** Selected property has coverage and a reachable antecedent, not a liveness certificate. Scale depth, queue count and legal RAM parameters together; registered staging depth 1 works with zero extra RAM latency.

Validated with the release Vigil binary: `--describe-logic` returned 36 target-domain APs, 0 cross-clock temporal domain(s), 0 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="br_fifo_shared_pstatic_flops.monitor.fv_checker", vig_target="no_deadlock_pop_a" *) module coverage;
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
