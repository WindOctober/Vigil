module combinational_dependencies (
  input  logic [7:0] left_i,
  input  logic [7:0] right_i,
  input  logic [7:0] mask_i,
  output logic [7:0] sum_o,
  output logic [7:0] masked_o,
  output logic       parity_o
);
  assign sum_o = left_i + right_i;

  always_comb begin
    masked_o = sum_o & mask_i;
    parity_o = ^masked_o;
  end
endmodule
