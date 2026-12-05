module div_progress(input wire i_clk, i_reset, i_wr, o_busy, o_valid);
no_restart: assume property (@(posedge i_clk) disable iff (i_reset) o_busy |-> !i_wr);
  divide_retires: assert property (@(posedge i_clk) disable iff (i_reset)
      i_wr && !o_busy |=> s_eventually o_valid);
endmodule

bind div div_progress progress (.*);
