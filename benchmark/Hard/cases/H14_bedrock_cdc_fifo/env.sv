module cdc_env(input logic clk, rst, push_rst, pop_rst, push_clk, pop_clk, push_valid, input logic [31:0] overlap_push, overlap_pop);
  bit first = 1'b1;
  always_ff @(posedge clk) first <= 1'b0;
  e1: assume property (@(posedge clk) first |-> rst);
  e2: assume property (@(posedge clk) ##1 !rst);
  e3: assume property (@(posedge clk) rst |-> push_rst);
  e4: assume property (@(posedge clk) rst |-> pop_rst);
  e5: assume property (@(posedge push_clk) !push_rst |=> !push_rst);
  e6: assume property (@(posedge pop_clk) !pop_rst |=> !pop_rst);
  e7: assume property (@(posedge push_clk) s_eventually !push_rst);
  e8: assume property (@(posedge pop_clk) s_eventually !pop_rst);
  e9: assume property (@(posedge clk) first |-> overlap_push == 'd0);
  e10: assume property (@(posedge clk) first |-> overlap_pop == 'd0);
  no_reset_push: assume property (@(posedge push_clk) push_rst |-> push_valid == 'd0);
endmodule
bind br_cdc_fifo_flops_fpv_monitor cdc_env env_i(.clk(clk), .rst(rst), .push_rst(push_rst), .pop_rst(pop_rst), .push_clk(push_clk), .pop_clk(pop_clk), .push_valid(push_valid), .overlap_push(dut.br_cdc_fifo_ctrl_1r1w.br_cdc_fifo_ctrl_push_1r1w.br_cdc_fifo_push_ctrl.br_cdc_fifo_push_flag_mgr.br_cdc_fifo_reset_overlap_checks.overlap_cycles), .overlap_pop(dut.br_cdc_fifo_ctrl_1r1w.br_cdc_fifo_ctrl_pop_1r1w_inst.br_cdc_fifo_pop_ctrl.br_cdc_fifo_pop_flag_mgr.br_cdc_fifo_reset_overlap_checks.overlap_cycles));
