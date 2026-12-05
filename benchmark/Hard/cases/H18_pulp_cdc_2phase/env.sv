module channel_monitor #(parameter int W = 1)(
    input logic src_clk_i, src_rst_ni, src_valid_i, src_ready_o,
    input logic [W-1:0] src_data_i, input logic dst_clk_i, dst_rst_ni, dst_ready_i);
  // Record asynchronous reassertion, including pulses wholly between sampling edges.
  // The startup sequence supplies exactly one falling POR edge. Clock progress
  // makes a second falling edge observable even if reset is already released.
  bit used_src_rst_ni = 0, repeated_src_rst_ni = 0;
  always_ff @(negedge src_rst_ni) begin
    repeated_src_rst_ni <= used_src_rst_ni;
    used_src_rst_ni <= 1'b1;
  end
  epoch_src_rst_ni: assume property (@(posedge src_clk_i) src_rst_ni && !repeated_src_rst_ni);
  // Record asynchronous reassertion, including pulses wholly between sampling edges.
  // The startup sequence supplies exactly one falling POR edge. Clock progress
  // makes a second falling edge observable even if reset is already released.
  bit used_dst_rst_ni = 0, repeated_dst_rst_ni = 0;
  always_ff @(negedge dst_rst_ni) begin
    repeated_dst_rst_ni <= used_dst_rst_ni;
    used_dst_rst_ni <= 1'b1;
  end
  epoch_dst_rst_ni: assume property (@(posedge dst_clk_i) dst_rst_ni && !repeated_dst_rst_ni);
  source_holds: assume property (@(posedge src_clk_i) disable iff (!src_rst_ni)
      src_valid_i && !src_ready_o |=> src_valid_i && $stable(src_data_i));
  // Only the downstream peer is fair. Sample it on its own independent clock.
  sink_service: assume property (@(posedge dst_clk_i) disable iff (!dst_rst_ni) s_eventually dst_ready_i);
  source_rearms: assert property (@(posedge src_clk_i) disable iff (!src_rst_ni)
      (src_valid_i && src_ready_o) |=> s_eventually src_ready_o);
endmodule
bind cc_cdc_2phase channel_monitor #(.W($bits(src_data_i))) m(.*);
