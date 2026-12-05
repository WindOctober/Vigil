// Finite non-vacuity witness only; not a design source or a proof premise.
`timescale 1ns/1ps
module witness;
  initial #50000 $fatal(1, "timeout: trigger or response missing");
  bit src_clk, dst_clk, rst_n;
  initial begin
    #5; src_clk=1; dst_clk=1;
    #5; src_clk=0; dst_clk=0;
    #1; rst_n=1;
    fork
      forever #5 src_clk=!src_clk;
      forever #7 dst_clk=!dst_clk;
    join
  end
  bit valid, ready; logic ack, visible; logic [15:0] payload;
  four_phase_env #(.Width(16), .SyncStages(3)) dut (.src_clk, .dst_clk, .rst_n,
      .src_valid(valid), .src_data(16'hcafe), .dst_ready(ready), .dst_valid(visible),
      .dst_data(payload), .src_ready(ack));
  initial begin
    wait(rst_n); @(negedge src_clk); #1; valid=1;
    @(posedge src_clk); if (!valid || ack) $fatal(1,"no blocked offer");
    $display("trigger %0t", $time);
    repeat (2) @(posedge dst_clk);
    do @(posedge dst_clk); while (!visible);
    @(negedge dst_clk); #1; ready=1;
    @(posedge dst_clk); if (!visible || payload!=16'hcafe) $fatal(1,"lost payload");
    do @(posedge src_clk); while (!ack);
    $display("four-phase acknowledgment %0t", $time); $finish;
  end
endmodule
