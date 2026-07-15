module whole_fixed_unpacked_array_expressions_unsupported (
  input  logic       clk_i,
  input  logic [3:0] a_i [0:1],
  input  logic [3:0] b_i [0:1],
  output logic       procedural_o,
  output logic       continuous_o
);
  always_comb begin : p_compare
    if (a_i == b_i)
      procedural_o = 1'b1;
    else
      procedural_o = 1'b0;
  end

  assign continuous_o = (a_i == b_i);

  WholeArrayProperty_A: assert property (
    @(posedge clk_i) (a_i == b_i)
  );
endmodule
