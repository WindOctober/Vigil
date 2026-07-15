module implicit_comb_nba_unsupported (
  input  logic data_i,
  output logic result_o
);
  // Legal SystemVerilog, but the update commits in the same-timeslot NBA
  // region rather than at a Vigil sampled transition step.
  always_comb begin : p_comb_nba
    result_o <= data_i;
  end
endmodule
