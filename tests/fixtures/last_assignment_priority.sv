module last_assignment_priority (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       override_i,
  input  logic [7:0] normal_i,
  input  logic [7:0] override_value_i,
  output logic [7:0] value_q
);
  // The later NBA wins when both assignments execute in this ordered block.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      value_q <= '0;
    end else begin
      value_q <= normal_i;
      if (override_i)
        value_q <= override_value_i;
    end
  end
endmodule
