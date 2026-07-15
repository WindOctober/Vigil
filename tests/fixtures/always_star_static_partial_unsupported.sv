module always_star_static_partial_unsupported (
  input  logic       data_i,
  output logic [3:0] q_o
);
  always @* begin : p_static_partial
    q_o[0] = data_i;
  end
endmodule
