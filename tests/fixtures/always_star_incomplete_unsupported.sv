module always_star_incomplete_unsupported (
  input  logic enable_i,
  input  logic data_i,
  output logic q_o
);
  always @* begin : p_incomplete
    if (enable_i)
      q_o = data_i;
  end
endmodule
