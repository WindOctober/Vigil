# H20_ot_prim_edn_req: Return a complete four-word entropy response

Uses the pinned generic flop chain, NRZ request/acknowledge protocol, data synchronizer and packer. `edn_bus_view.sv` contains only the exact bus width and two packed interface types from `edn_pkg.sv:12,16–24`; the full original is in `upstream/`. It is not a behavioral EDN model. Consumer holds a pending request; EDN owes service on its **own** clock only for a real remote request. No unsolicited ACK and no response change between requests. No bound and no fairness on the local ACK.

**Clock contract.** Joint cold POR is asserted and sampled in both domains, then released while both clocks are low. Each POR monitor records a second asynchronous assertion, even between samples; fair local sampling rules out such a warm reset. Only the finite startup aligns clocks. In operation each root progresses independently with no interval, and owned data changes from phase 0.

**Non-vacuity.** Raise `req_i` from the reset-empty packer with EDN response zero: request pending and `ack_o=0` is SAT. Independently simulated the pinned packer + handshake with local/EDN periods 10/22, packet held and four successive remote words 1,2,3,4. Observed four remote handshakes and `data_o=00000004000000030000000200000001` on local ACK. Continue idle after ACK; the EDN premise is conditional.

**Result.** The two periods are a witness, not a manifest constraint. No bounded latency check (`MaxLatency=0`).

Validated with the release Vigil binary: `--describe-logic` returned 4 target-domain APs, 1 cross-clock temporal domain(s), 3 cross-clock step premise(s). The universal graph gave **Proven for abstraction coverage**: initial domain SAT, initial and successor uncovered queries both UNSAT. The separate trigger prefix also had a SAT terminal domain.

**Replay** (from this directory, with Vigil and its solver environment on PATH; use an empty temporary `$D`). `checks/trigger-init.toml.fragment` is only a diagnostic startup replacement, not the benchmark manifest. The same unmodified design and monitor are used.

```sh
vigil --case vigil.toml --output-dir "$D/logic" --describe-logic
cat > "$D/U.sva" <<'SV'
(* vig_scope="prim_edn_req.m", vig_target="entropy_request_completes" *) module coverage;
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

- `lowRISC/opentitan`: `84d10d4acf4dd844a496a00b33a0e53689cf9259`
