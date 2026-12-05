// Functional cut: no DV/countermeasure headers. Keep the normal functional
// assertion and the upstream state-register instantiation macro.
`ifndef PRIM_ASSERT_SV
`define PRIM_ASSERT_SV
`define ASSERT(name,expr) name: assert property (@(posedge clk_i) disable iff (!rst_ni) expr);
`include "prim_flop_macros.sv"
`endif
