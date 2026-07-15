module conditional_hold (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       enable_i,
  input  logic [7:0] data_i,
  output logic [7:0] value_q
);
  // The missing else is an intentional sequential hold, not an
  // unconstrained next value.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni)
      value_q <= '0;
    else if (enable_i)
      value_q <= data_i;
  end
endmodule
