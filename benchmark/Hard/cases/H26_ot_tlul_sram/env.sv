// Compile only this leaf in its upstream synthesis view: its vector-sensitive
// always @(tl_i) contains two simulation-only immediate assertions, not hardware.
// All datapath assignments and the complete protocol checker are unchanged.
`define SYNTHESIS
`include "upstream/opentitan/hw/ip/tlul/rtl/tlul_rsp_intg_gen.sv"
`undef SYNTHESIS

// Bind the upstream Device endpoint checker, including its original assumptions.
bind tlul_adapter_sram tlul_assert #(.EndpointType("Device")) checker_i (
    .clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o));
module sram_progress(input logic clk_i, rst_ni, req_o, gnt_i, we_o, rvalid_i, d_ready);
  d_sink_fair: assume property (@(posedge clk_i) disable iff (!rst_ni) s_eventually d_ready);
  // Pipelined one-cycle SRAM: one return per accepted read and no spurious read returns.
  read_latency: assume property (@(posedge clk_i) disable iff (!rst_ni)
      1'b1 |=> rvalid_i == $past(req_o && gnt_i && !we_o));
endmodule
bind tlul_adapter_sram sram_progress memory_contract (.clk_i, .rst_ni, .req_o, .gnt_i,
    .we_o, .rvalid_i, .d_ready(tl_i.d_ready));
