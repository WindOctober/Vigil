module cdc_env(input logic clk, rst, push_rst, pop_rst, push_clk, pop_clk, push_valid, input logic [31:0] overlap_push, overlap_pop);
  bit first = 1'b1;
  // Flush the 2-stage unreset Gray delay lines (PushCountDelay/PopCountDelay=2)
  // and then the 3-stage unreset CDC synchronizers (NumSyncStages=3) in both
  // clock domains before releasing reset.
  logic [1:0] push_flush = 2'd0;
  logic [1:0] pop_flush = 2'd0;
  logic [1:0] push_sync_flush = 2'd0;
  logic [1:0] pop_sync_flush = 2'd0;
  wire reset_flushed = (push_sync_flush == 2'd3) && (pop_sync_flush == 2'd3);

  always_ff @(posedge clk) first <= 1'b0;
  always_ff @(posedge push_clk) begin
    if (push_rst && push_flush != 2'd3)
      push_flush <= push_flush + 2'd1;
    else if (push_rst && push_flush == 2'd3 && pop_flush == 2'd3 && push_sync_flush != 2'd3)
      push_sync_flush <= push_sync_flush + 2'd1;
  end
  always_ff @(posedge pop_clk) begin
    if (pop_rst && pop_flush != 2'd3)
      pop_flush <= pop_flush + 2'd1;
    else if (pop_rst && push_flush == 2'd3 && pop_flush == 2'd3 && pop_sync_flush != 2'd3)
      pop_sync_flush <= pop_sync_flush + 2'd1;
  end

  e1: assume property (@(posedge clk) first |-> rst);
  e2: assume property (@(posedge clk) !reset_flushed |-> rst);
  e2b: assume property (@(posedge clk) !rst |=> !rst);
  e2c: assume property (@(posedge clk) s_eventually !rst);
  e3: assume property (@(posedge clk) rst |-> push_rst);
  e3b: assume property (@(posedge push_clk) !reset_flushed |-> push_rst);
  e4: assume property (@(posedge clk) rst |-> pop_rst);
  e4b: assume property (@(posedge pop_clk) !reset_flushed |-> pop_rst);
  e5: assume property (@(posedge push_clk) !push_rst |=> !push_rst);
  e6: assume property (@(posedge pop_clk) !pop_rst |=> !pop_rst);
  e7: assume property (@(posedge push_clk) s_eventually !push_rst);
  e8: assume property (@(posedge pop_clk) s_eventually !pop_rst);
  e9: assume property (@(posedge clk) first |-> overlap_push == 'd0);
  e10: assume property (@(posedge clk) first |-> overlap_pop == 'd0);
  no_reset_push: assume property (@(posedge push_clk) push_rst |-> push_valid == 'd0);
endmodule
bind br_cdc_fifo_flops_fpv_monitor cdc_env env_i(.clk(clk), .rst(rst), .push_rst(push_rst), .pop_rst(pop_rst), .push_clk(push_clk), .pop_clk(pop_clk), .push_valid(push_valid), .overlap_push(dut.br_cdc_fifo_ctrl_1r1w.br_cdc_fifo_ctrl_push_1r1w.br_cdc_fifo_push_ctrl.br_cdc_fifo_push_flag_mgr.br_cdc_fifo_reset_overlap_checks.overlap_cycles), .overlap_pop(dut.br_cdc_fifo_ctrl_1r1w.br_cdc_fifo_ctrl_pop_1r1w_inst.br_cdc_fifo_pop_ctrl.br_cdc_fifo_pop_flag_mgr.br_cdc_fifo_reset_overlap_checks.overlap_cycles));
