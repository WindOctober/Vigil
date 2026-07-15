module non_integral_assertion_predicates_unsupported (
  input logic clk_i,
  input logic rst_ni,
  input logic gate_i,
  input logic data_i
);
  initial begin : p_initial
    RealCastImmediate_M: assume (real'(data_i));
  end

  RealLiteralProperty_A: assert property (@(posedge clk_i) 0.5);
  StringProperty_A: assert property (@(posedge clk_i) "x");
  RealCompareProperty_A: assert property (@(posedge clk_i) (1.5 > 1.0));
  RealDisable_A: assert property (
    @(posedge clk_i) disable iff (real'(rst_ni)) data_i
  );
  RealClockIff_A: assert property (
    @(posedge clk_i iff real'(gate_i)) data_i
  );
endmodule
