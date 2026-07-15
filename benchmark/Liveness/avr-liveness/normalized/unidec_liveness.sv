module vigil_avr_unidec_liveness_checker (
    input logic        clk,
    input logic [15:0] word
);
  TrapEventually_A: assert property (@(posedge clk)
      1'b1 |-> s_eventually word == 16'd0);
endmodule

bind main vigil_avr_unidec_liveness_checker i_vigil_liveness (
    .clk(clk),
    .word(word)
);
