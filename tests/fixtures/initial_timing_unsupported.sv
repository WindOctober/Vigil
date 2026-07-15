module initial_timing_unsupported (
  input  logic clk_i,
  input  logic data_i,
  output logic state_q
);
  initial begin : p_delayed_assumption
    @(posedge clk_i) Delayed_M: assume (data_i);
  end

  initial begin : p_event_blocking_write
    @(posedge clk_i) state_q = data_i;
  end
endmodule
