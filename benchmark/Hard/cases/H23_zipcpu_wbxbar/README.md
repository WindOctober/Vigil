# H23_zipcpu_wbxbar: Starvation of master 3 at Wishbone slave 0

Authored negative control. Readers may start independently or stay idle. Once started they issue pipelined reads of address zero, never aborting a stalled read. No slave error or stall, exactly one registered ACK per accepted transfer. No assumptions on arbitration choice, DUT grant or starvation. The configured two-slave address map decodes zero exclusively to slave 0.

**Non-vacuity.** Start masters 0 and 3 together after reset. One decode edge later `request[3][0] && !grant[3][0]` is SAT. Also replayed 512 cycles against **both** raw upstream RTL and the compiled views: 512 master-3 request samples, zero grants to 3, 509 ACKs to master 0. The per-cycle request/grant, ACK/stall and slave cycle/strobe/ACK traces matched. Readers can legally continue with the same responsive slave.

**Result.** Expected **refuted**, not certified refuted. `*_scoped.sv` and `skidbuffer_comb.sv` are SystemVerilog compilation views, not byte-identical upstream RTL. Loop counters are local and combinational decoders use `always_comb` to avoid competing procedural writers and unsupported time-zero scheduling. The index decoder’s originally explicit vector sensitivity list becomes combinational as in synthesis (on zero regrant it selects the current registered index). Original grant equations, storage, reset, skid/decoder and consistency checks remain. No all-state simulation equivalence claim. See `checks/contention_tb.sv`; compile this testbench once with the three `upstream/wb/rtl/*.v` and once with the three view files, **without** `env.sv` in either simulation.

Validated with the release Vigil binary: `--describe-logic` returned 10 target-domain APs, 0 cross-clock temporal domain(s), 0 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="wbxbar.m", vig_target="no_starve_30" *) module coverage;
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

- `ZipCPU/wb2axip`: `2e8d3bc2d26ddc33d1881022a2a2b9d3f0c16b9b`
