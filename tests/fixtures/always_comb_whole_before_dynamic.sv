module always_comb_whole_before_dynamic (
  input  logic [1:0] index_i,
  input  logic       data_i,
  output logic [3:0] q_o
);
  always_comb begin : p_whole_before_dynamic
    q_o = '0;
    q_o[index_i] = data_i;
  end
endmodule
