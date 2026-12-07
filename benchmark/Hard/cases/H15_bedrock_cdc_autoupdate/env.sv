module cdc_env(input logic clk, src_clk, dst_clk, rst, src_rst, dst_rst);
  bit first = 1'b1;
  always_ff @(posedge clk) first <= 1'b0;
  e1: assume property (@(posedge clk) first |-> rst);
  e2: assume property (@(posedge clk) ##1 !rst);
  e3: assume property (@(posedge clk) rst |-> src_rst);
  e4: assume property (@(posedge clk) rst |-> dst_rst);
  e5: assume property (@(posedge src_clk) !src_rst |=> !src_rst);
  e6: assume property (@(posedge dst_clk) !dst_rst |=> !dst_rst);
  e7: assume property (@(posedge src_clk) s_eventually !src_rst);
  e8: assume property (@(posedge dst_clk) s_eventually !dst_rst);
endmodule
bind br_cdc_stable_data_autoupdate_fpv_monitor cdc_env env_i(.clk(clk), .rst(rst), .src_clk(src_clk), .dst_clk(dst_clk), .src_rst(src_rst), .dst_rst(dst_rst));
