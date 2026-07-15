module always_comb_dynamic_lvalue_unsupported (
  input  logic [1:0] index_i,
  input  logic       data_i,
  output logic [3:0] q_o
);
  always_comb begin : p_dynamic_partial
    q_o[index_i] = data_i;
  end
endmodule
