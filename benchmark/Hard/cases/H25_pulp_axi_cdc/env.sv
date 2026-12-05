`include "axi/typedef.svh"
package bench_axi;
  typedef logic [31:0] addr_t;
  typedef logic [31:0] data_t;
  typedef logic [3:0] strb_t;
  typedef logic [1:0] id_t;
  typedef logic user_t;
  `AXI_TYPEDEF_ALL(bus, addr_t, id_t, data_t, strb_t, user_t)
endpackage
module axi_cdc_env import bench_axi::*; #(parameter int LogDepth=2, SyncStages=2)(
    input logic src_clk, dst_clk, rst_n, input bus_req_t src_req, input bus_resp_t dst_resp,
    output bus_resp_t src_resp, output bus_req_t dst_req);
  axi_cdc #(.LogDepth(LogDepth), .SyncStages(SyncStages), .aw_chan_t(bus_aw_chan_t),
      .ar_chan_t(bus_ar_chan_t), .b_chan_t(bus_b_chan_t), .w_chan_t(bus_w_chan_t),
      .r_chan_t(bus_r_chan_t), .axi_req_t(bus_req_t), .axi_resp_t(bus_resp_t)) dut (
      .src_clk_i(src_clk), .src_rst_ni(rst_n), .src_req_i(src_req), .src_resp_o(src_resp),
      .dst_clk_i(dst_clk), .dst_rst_ni(rst_n), .dst_req_o(dst_req), .dst_resp_i(dst_resp));
  // The target observes only source clock samples. The endpoint contract uses
  // destination samples, so a response pulse cannot be lost to clock phase.
  ar_sink_fair: assume property (@(posedge dst_clk) disable iff (!rst_n) s_eventually dst_resp.ar_ready);
  read_responder: assume property (@(posedge dst_clk) disable iff (!rst_n)
      dst_req.ar_valid && dst_resp.ar_ready && dst_req.ar.id == 1 |=>
          s_eventually (dst_resp.r_valid && dst_resp.r.id == 1 && dst_resp.r.last));
  hold_response: assume property (@(posedge dst_clk) disable iff (!rst_n)
      dst_resp.r_valid && !dst_req.r_ready |=> dst_resp.r_valid && $stable(dst_resp.r));
  source_drains_r: assume property (@(posedge src_clk) disable iff (!rst_n) s_eventually src_req.r_ready);
  read_round_trip: assert property (@(posedge src_clk) disable iff (!rst_n)
      src_req.ar_valid && src_resp.ar_ready && src_req.ar.id == 1 |=>
          s_eventually (src_resp.r_valid && src_req.r_ready && src_resp.r.id == 1 && src_resp.r.last));
endmodule
