// Finite non-vacuity witness only; not a design source or a proof premise.
`timescale 1ns/1ps
module witness;
  initial #50000 $fatal(1, "timeout: trigger or response missing");
  bit clk, rst = 1;
  always #5 clk = !clk;
  task automatic start;
    @(posedge clk); @(negedge clk); #1; rst = 0;
  endtask
  import bench_axi::*;
  bus_ar_chan_t offered, fragment; bit valid_i, ready_i; logic ready_o, valid_o;
  ax_fragment_env #(.MaxTxns(4),.FragmentBeats(2)) dut (.clk,.rst_n(!rst),.offered,.valid_i,.ready_o,
      .fragment,.valid_o,.ready_i,.cnt_id('0),.cnt_req(1'b0),.cnt_dec(1'b0),.cnt_set_err(1'b0),
      .cnt_gnt(),.cnt_err(),.cnt_len());
  initial begin
    offered='0; start(); valid_i=1; offered.id=1; offered.addr='h1000;
    offered.len=15; offered.size=2; offered.cache=2; offered.burst=axi_pkg::BURST_INCR;
    do @(posedge clk); while (!ready_o);
    $display("accepted 16-beat request %0t", $time);
    @(negedge clk); #1; valid_i=0;
    for (int i=0;i<8;i++) begin
      @(negedge clk); #1; ready_i=1;
      @(posedge clk);
      if (!valid_o || fragment.len!=1 || fragment.addr!=32'h1000+8*i || fragment.id!=1) $fatal(1,"bad fragment %d",i);
      @(negedge clk); #1; ready_i=0;
    end
    $display("all eight fragments transferred %0t", $time); $finish;
  end
endmodule
