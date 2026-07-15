module assertion_contextual_clock (
  input logic clk_i,
  input logic req_i
);
  always @(posedge clk_i) begin : p_context
    Context_A: assert property (req_i);
  end
endmodule
