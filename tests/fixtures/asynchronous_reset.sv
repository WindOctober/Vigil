module asynchronous_reset (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic [3:0] data_i,
  output logic [3:0] state_q
);
  // negedge rst_ni is a trigger distinct from posedge clk_i. On that event
  // the reset update occurs without waiting for a clock edge.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni)
      state_q <= 4'h0;
    else
      state_q <= data_i;
  end
endmodule
