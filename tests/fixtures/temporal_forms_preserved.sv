module temporal_forms_preserved (
  input logic       clk_i,
  input logic       abort_i,
  input logic [1:0] select_i,
  input logic       req_i,
  input logic       gnt_i
);
  Abort_A: assert property (
    @(posedge clk_i) accept_on (abort_i) (req_i |-> gnt_i)
  );

  Case_A: assert property (
    @(posedge clk_i) case (select_i)
      2'b00: req_i;
      2'b01, 2'b10: gnt_i;
      default: req_i |-> gnt_i;
    endcase
  );
endmodule
