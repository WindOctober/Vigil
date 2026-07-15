module guarded_immediate_unsupported (
  input  logic data_i,
  input  logic gate_i,
  output logic passthrough_o
);
  always_comb begin : p_guarded_assumption
    passthrough_o = data_i;
    if (gate_i)
      Guarded_M: assume (data_i);
  end
endmodule
