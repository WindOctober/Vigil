// Finite non-vacuity witness only; not a design source or a proof premise.
`timescale 1ns/1ps
module witness;
  import tlul_pkg::*;
  import prim_mubi_pkg::*;
  bit clk, rst_n, grant, returned;
  always #5 clk=!clk;
  tl_h2d_t h; tl_d2h_t d;
  logic req, we;
  bit accepted_read;
  always @(posedge clk) accepted_read <= rst_n && req && grant && !we;
  always @(negedge clk) #2 returned = accepted_read;
  tlul_adapter_sram #(.SramAw(12), .SramDw(64), .Outstanding(4)) dut (
      .clk_i(clk),.rst_ni(rst_n),.tl_i(h),.tl_o(d),.en_ifetch_i(MuBi4False),
      .req_o(req),.we_o(we),.gnt_i(grant),.rvalid_i(returned),.rdata_i(64'h1234),.rerror_i('0),
      .readback_en_i(MuBi4False),.rmw_intg_chk_en_i(MuBi4False),.wr_collision_i(1'b0),.write_pending_i(1'b0),
      .req_type_o(),.addr_o(),.wdata_o(),.wmask_o(),.intg_error_o(),.user_rsvd_o(),
      .compound_txn_in_progress_o(),.readback_error_o(),.rmw_intg_error_o());
  initial #5000 $fatal(1,"timeout: trigger or response missing");
  initial begin
    h=TL_H2D_DEFAULT; h.d_ready=0;
    @(posedge clk); @(negedge clk); #1; rst_n=1; grant=1;
    h.a_valid=1; h.a_opcode=Get; h.a_mask='1; h.a_size=2; h.a_source=0;
    h.a_user.instr_type=MuBi4False;
    do @(posedge clk); while (!d.a_ready);
    if (!req || we) $fatal(1,"no preceding SRAM read");
    @(negedge clk); #1; h.a_opcode=tl_a_op_e'(7); h.a_source=1;
    do @(posedge clk); while (!d.a_ready);
    $display("accepted invalid opcode behind legal read %0t", $time);
    @(negedge clk); #1; h.a_valid=0;
    repeat (3) @(negedge clk); #1; h.d_ready=1;
    do @(posedge clk); while (!d.d_valid);
    if (d.d_source!=0 || d.d_error) $fatal(1,"legal read was not first");
    do @(posedge clk); while (!d.d_valid);
    if (d.d_source!=1 || !d.d_error) $fatal(1,"missing error for watched request");
    $display("watched D error returned %0t", $time); $finish;
  end
endmodule
