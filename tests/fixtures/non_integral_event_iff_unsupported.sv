module non_integral_event_iff_unsupported (
  input  logic clk_i,
  input  logic gate_i,
  input  logic data_i,
  output logic data_q
);
  always_ff @(posedge clk_i iff real'(gate_i)) begin : p_event_iff
    data_q <= data_i;
  end
endmodule
