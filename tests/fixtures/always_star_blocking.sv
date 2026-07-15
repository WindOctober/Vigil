module always_star_blocking (
  input  logic left_i,
  input  logic right_i,
  output logic result_o
);
  always @* begin : p_comb
    result_o = left_i & right_i;
  end
endmodule
