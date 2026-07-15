module unsupported_constructs (
  input  logic clk_i,
  input  logic gate_i,
  input  logic data_i,
  output logic latch_q,
  output logic delayed_q
);
  // These constructs are legal SystemVerilog but outside the v0.1 lowering
  // boundary. They must produce explicit conservative diagnostics, never an
  // silently incomplete transition relation.
  always_latch begin
    if (gate_i)
      latch_q <= data_i;
  end

  always @(posedge clk_i) begin
    #1 delayed_q <= data_i;
  end
endmodule
