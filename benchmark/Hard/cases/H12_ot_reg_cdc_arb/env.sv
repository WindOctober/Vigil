// prim_sync_reqack.sv:13-15: before either reset episode ends it must
// have overlapped the peer reset. No requirement on release order or delay.
module paired_reset_env(input logic clk_src_i, rst_src_ni, rst_dst_ni);
  logic src_saw_overlap, dst_saw_overlap;
  wire both_low = !rst_src_ni && !rst_dst_ni;
  always_ff @(posedge both_low or posedge rst_src_ni) begin
    if (rst_src_ni) src_saw_overlap <= 1'b0;
    else src_saw_overlap <= 1'b1;
  end
  always_ff @(posedge both_low or posedge rst_dst_ni) begin
    if (rst_dst_ni) dst_saw_overlap <= 1'b0;
    else dst_saw_overlap <= 1'b1;
  end
  src_release: assume property (@(posedge rst_src_ni) src_saw_overlap);
  dst_release: assume property (@(posedge rst_dst_ni) dst_saw_overlap);
  // A reset episode held forever has no release edge, but still needs a peer
  // overlap. Neither peer is required to release or to respond within a bound.
  src_pair: assume property (@(posedge clk_src_i) s_eventually (rst_src_ni || src_saw_overlap));
  dst_pair: assume property (@(posedge clk_src_i) s_eventually (rst_dst_ni || dst_saw_overlap));
endmodule
bind prim_reg_cdc_arb paired_reset_env paired_rst(.clk_src_i, .rst_src_ni, .rst_dst_ni);
