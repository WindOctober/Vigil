`include "axi/typedef.svh"
package bench_axi;
  typedef logic [31:0] addr_t;
  typedef logic [31:0] data_t;
  typedef logic [3:0] strb_t;
  typedef logic [1:0] id_t;
  typedef logic user_t;
  `AXI_TYPEDEF_ALL(bus, addr_t, id_t, data_t, strb_t, user_t)
endpackage
module ax_fragment_env import bench_axi::*; #(parameter int MaxTxns=4, FragmentBeats=2)(
    input logic clk, rst_n, input bus_ar_chan_t offered, input logic valid_i,
    output logic ready_o, output bus_ar_chan_t fragment, output logic valid_o, input logic ready_i,
    input id_t cnt_id, input logic cnt_req, cnt_dec, cnt_set_err,
    output logic cnt_gnt, cnt_err, output axi_pkg::len_t cnt_len);
  // The actual AX-channel controller including its per-ID queue and outstanding counters.
  axi_burst_splitter_gran_ax_chan #(.chan_t(bus_ar_chan_t), .IdWidth($bits(id_t)), .MaxTxns(MaxTxns)) dut (
      .clk_i(clk), .rst_ni(rst_n), .len_limit_i(axi_pkg::len_t'(FragmentBeats-1)),
      .ax_i(offered), .ax_valid_i(valid_i), .ax_ready_o(ready_o),
      .ax_o(fragment), .ax_valid_o(valid_o), .ax_ready_i(ready_i),
      .cnt_id_i(cnt_id), .cnt_req_i(cnt_req), .cnt_dec_i(cnt_dec), .cnt_set_err_i(cnt_set_err),
      .cnt_gnt_o(cnt_gnt), .cnt_len_o(cnt_len), .cnt_err_o(cnt_err));
  ar_sink_fair: assume property (@(posedge clk) disable iff (!rst_n) s_eventually ready_i);
  // Watch a legal aligned 16-beat INCR. FragmentBeats is one of 1, 2, 4, 8.
  final_fragment_transfers: assert property (@(posedge clk) disable iff (!rst_n)
      valid_i && ready_o && offered.id == 1 && offered.len == 15 && offered.size == 2 &&
      offered.burst == axi_pkg::BURST_INCR && offered.cache[1] && offered.addr == 'h1000 |=>
          s_eventually (valid_o && ready_i && fragment.id == 1 && fragment.len == FragmentBeats-1 &&
                        fragment.addr == 'h1040 - 4*FragmentBeats));
endmodule
