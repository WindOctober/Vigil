# AutoSVA Annotated CVA6 Suite

## Provenance

- Upstream: <https://github.com/morenes/cva6/tree/autosva>
- Pinned commit: `60f8aa07956e2528a61020a6fff5b2d25561b735`
- License: Solderpad Hardware License 0.51, with the Apache-2.0 option stated
  in `upstream/LICENSE`.
- Paper and AutoSVA artifact: <https://arxiv.org/abs/2104.04003> and
  <https://github.com/PrincetonUniversity/AutoSVA>.

`upstream/` retains the exact Slang-elaboration closure for the selected MMU,
PTW, and TLB modules: 9 SystemVerilog files plus upstream license/provenance
material. FPU, cache, AXI, PLIC, debug implementation, LSU/load/store, FPGA,
simulation, and unrelated processor RTL are excluded.

## Vigil Scope

Three retained RTL modules contain 7 transaction annotations:

- `ptw.sv`: 3;
- `tlb.sv`: 2;
- `mmu.sv`: 2.

Each annotation denotes an incoming or outgoing request/response contract.
AutoSVA expands one contract into safety, data-integrity, outstanding-request,
fairness, and eventual-response properties. Canonical AutoSVA case records
identify the selected generated monitor and CVA6 DUT source directly.

Vigil does not duplicate generated files that are already present in
`../autosva/upstream/ft_{ptw,tlb,mmu}`. Case records point to those monitors.
The omitted LSU/load/store annotations had no committed generated monitor and
are not canonical liveness tasks.

For the MMU cases, `normalized/mmu.sv` makes the PTW `pmpaddr_i` connection
explicit. The packed source and port declarations are unchanged: the narrower
port receives the low bits of the entire packed vector, not a per-entry slice.
No port-width diagnostic is disabled.

The original `autosva.py` is Python 2 code and the committed SBY projects do
not constitute an unbounded open-tool baseline. The source and generated SVA
remain useful benchmark inputs, but published JasperGold results and reported
bug findings must be distinguished from locally reproduced results.

Run a frontend check for one annotation with:

```bash
python3 ../tools/check_case.py autosva-cva6.ptw.ptw_req
```
