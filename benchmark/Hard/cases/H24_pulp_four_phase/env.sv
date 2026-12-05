module four_phase_env #(parameter int Width=16, SyncStages=3)(
    input logic src_clk, dst_clk, rst_n, src_valid, dst_ready,
    input logic [Width-1:0] src_data,
    output logic src_ready, dst_valid, output logic [Width-1:0] dst_data);
  // In coupled mode source ready acknowledges the entire four-phase exchange.
  cc_cdc_4phase #(.data_t(logic [Width-1:0]), .Decoupled(0), .SyncStages(SyncStages)) dut (
      .src_clk_i(src_clk), .src_rst_ni(rst_n), .src_valid_i(src_valid),
      .src_ready_o(src_ready), .src_data_i(src_data), .dst_clk_i(dst_clk),
      .dst_rst_ni(rst_n), .dst_valid_o(dst_valid), .dst_ready_i(dst_ready), .dst_data_o(dst_data));
  hold_offer: assume property (@(posedge src_clk) disable iff (!rst_n)
      src_valid && !src_ready |=> src_valid && $stable(src_data));
  sink_fair: assume property (@(posedge dst_clk) disable iff (!rst_n) s_eventually dst_ready);
  four_phase_ack: assert property (@(posedge src_clk) disable iff (!rst_n)
      src_valid && !src_ready |=> s_eventually src_ready);
endmodule
