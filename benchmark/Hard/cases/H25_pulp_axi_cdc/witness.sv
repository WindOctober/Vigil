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
  import bench_axi::*;
  bus_req_t src_req, dst_req; bus_resp_t src_resp, dst_resp;
  axi_cdc_env #(.LogDepth(2), .SyncStages(2)) dut (.*);
  initial begin
    src_req='0; dst_resp='0;
    wait(rst_n); @(negedge src_clk); #1;
    src_req.ar_valid=1; src_req.ar.id=1; src_req.ar.addr='h1000;
    src_req.ar.burst=axi_pkg::BURST_INCR; src_req.ar.size=2;
    do @(posedge src_clk); while (!src_resp.ar_ready);
    $display("accepted watched AR %0t", $time);
    @(negedge src_clk); #1; src_req.ar_valid=0;
    do @(posedge dst_clk); while (!dst_req.ar_valid);
    @(negedge dst_clk); #1; dst_resp.ar_ready=1;
    @(posedge dst_clk); if (!(dst_req.ar_valid && dst_req.ar.id==1 && dst_req.ar.addr=='h1000)) $fatal;
    @(negedge dst_clk); #1; dst_resp.r_valid=1; dst_resp.r.id=1; dst_resp.r.last=1;
    dst_resp.r.data='hdecafbad;
    do @(posedge dst_clk); while (!dst_req.r_ready);
    @(negedge dst_clk); #1; dst_resp.r_valid=0;
    do @(posedge src_clk); while (!src_resp.r_valid);
    @(negedge src_clk); #1; src_req.r_ready=1;
    @(posedge src_clk); if (!(src_resp.r_valid && src_resp.r.id==1 && src_resp.r.last &&
                               src_resp.r.data=='hdecafbad)) $fatal(1,"response mismatch");
    $display("accepted matching RLAST %0t", $time); $finish;
  end
endmodule
