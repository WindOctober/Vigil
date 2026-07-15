module procedural_concurrent_assumption_unsupported (
  input logic clk_i,
  input logic enable_i,
  input logic data_i
);
  always @(posedge clk_i) begin : p_check
    if (enable_i)
      Enabled_M: assume property (data_i);
  end
endmodule
