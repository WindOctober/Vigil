// The Jasper driver applies !rst_ni during reset analysis, then releases reset.
module vigil_fpv_environment(input logic rst_ni);
  always_comb ResetReleased: assume (rst_ni === 1'b1);
endmodule
