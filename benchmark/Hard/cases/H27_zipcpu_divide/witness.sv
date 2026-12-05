// Finite non-vacuity witness only; not a design source or a proof premise.
`timescale 1ns/1ps
module witness;
  initial #50000 $fatal(1, "timeout: trigger or response missing");
  bit clk, rst = 1;
  always #5 clk = !clk;
  task automatic start;
    @(posedge clk); @(negedge clk); #1; rst = 0;
  endtask
  bit issue; logic busy, valid; logic [31:0] quotient;
  div #(.BW(32),.LGBW(5)) dut (.i_clk(clk),.i_reset(rst),.i_wr(issue),.i_signed(1'b1),
      .i_numerator(-32'd100),.i_denominator(32'd7),.o_busy(busy),.o_valid(valid),
      .o_quotient(quotient),.o_flags(),.o_err());
  initial begin
    start(); issue=1;
    @(posedge clk); if (busy || !issue) $fatal(1,"divide not accepted");
    $display("issued signed division %0t", $time);
    @(negedge clk); #1; issue=0;
    @(posedge clk); if (!busy) $fatal;
    do @(posedge clk); while (!valid);
    if (quotient != -32'd14) $fatal(1,"wrong quotient");
    $display("signed quotient valid %0t", $time); $finish;
  end
endmodule
