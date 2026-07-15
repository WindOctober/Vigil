module procedural_sampled_value_unsupported (
  input  logic       clk_i,
  input  logic       data_i,
  output logic [5:0] sampled_o,
  output logic       guarded_o
);
  // All six sampled-value functions are legal in this clock-inferred
  // procedural context. Vigil v0.1 must nevertheless fail closed because its
  // procedural equation IR has no sampling-clock or history representation.
  always_ff @(posedge clk_i) begin
    sampled_o[0] <= $past(data_i);
    sampled_o[1] <= $stable(data_i);
    sampled_o[2] <= $rose(data_i);
    sampled_o[3] <= $fell(data_i);
    sampled_o[4] <= $changed(data_i);
    sampled_o[5] <= $sampled(data_i);
    if ($rose(data_i))
      guarded_o <= data_i;
    else
      guarded_o <= 1'b0;
  end

  // Concurrent Property IR does retain this sampling event and operator.
  StableProperty_A: assert property (@(posedge clk_i) $stable(data_i));
endmodule
