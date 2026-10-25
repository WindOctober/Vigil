module timing_controlled_immediate_unsupported (
  input logic clk_i,
  input logic data_i
);
  initial begin : p_delayed_assumption
    @(posedge clk_i) begin
      Delayed_M: assume (data_i);
      Delayed_A: assert (data_i);
    end
  end
endmodule
