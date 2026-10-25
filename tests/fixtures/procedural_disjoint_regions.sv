module procedural_disjoint_regions (
  input  logic       clk_i,
  input  logic [1:0] data_i,
  output logic [1:0] state_o
);
  always @(posedge clk_i)
    state_o[0] <= data_i[0];

  always @(posedge clk_i)
    state_o[1] <= data_i[1];
endmodule
