module event_blocking_state_unsupported (
  input  logic clk_i,
  input  logic data_i,
  output logic value_q
);
  // This update occurs in the Active region only when the event fires. The
  // v0.1 directed equation subset deliberately rejects the resulting shared
  // scheduling/race semantics instead of calling it a same-step equation.
  always @(posedge clk_i) begin : p_event_blocking
    value_q = data_i;
  end
endmodule
