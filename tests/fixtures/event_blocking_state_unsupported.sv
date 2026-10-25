module event_blocking_state_unsupported (
  input  logic clk_i,
  input  logic data_i,
  output logic value_q
);
  always @(posedge clk_i) begin : p_event_blocking
    value_q = data_i;
  end
endmodule
