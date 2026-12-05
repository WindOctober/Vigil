// Finite non-vacuity witness only; not a design source or a proof premise.
`timescale 1ns/1ps
module witness;
  initial #50000 $fatal(1, "timeout: trigger or response missing");
  bit clk, rst = 1;
  always #5 clk = !clk;
  task automatic start;
    @(posedge clk); @(negedge clk); #1; rst = 0;
  endtask
  import abr_params_pkg::*;
  bit launch; logic idle, s1_done, s2_done, t0_done, s12, t0; int cyc;
  // Provide unpacker returns with periodic drain gaps during each active phase.
  bit s12_valid, t0_valid;
  always @(negedge clk) begin
    #2; cyc = rst ? 0 : cyc+1;
    s12_valid = s12 && cyc[1];
    t0_valid = t0 && cyc[1];
  end
  skdecode_ctrl #(.MLDSA_N(256),.MLDSA_K(8),.MLDSA_L(7)) dut (.clk,.reset_n(!rst),
      .zeroize(1'b0),.skdecode_enable(launch),.src_base_addr('0),.dest_base_addr('h20),
      .s1s2_valid(s12_valid),.t0_valid(t0_valid),.s1s2_enable(s12),.t0_enable(t0),
      .skdecode_done(idle),.s1_done,.s2_done,.t0_done,.mem_a_wr_req(),.mem_b_wr_req(),
      .kmem_a_rd_req(),.kmem_b_rd_req());
  initial begin
    start(); launch=1;
    @(posedge clk); if (!idle || s1_done || s2_done || t0_done) $fatal(1,"not fresh");
    $display("accepted fresh decode %0t", $time);
    @(negedge clk); #1; launch=0;
    @(posedge clk); if (idle) $fatal(1,"did not start");
    do @(posedge clk); while (!(idle && s1_done && s2_done && t0_done));
    $display("all three decode phases finished %0t", $time); $finish;
  end
endmodule
