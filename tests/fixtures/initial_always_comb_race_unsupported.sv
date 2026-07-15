module initial_always_comb_race_unsupported (
  input logic input_i
);
  logic observed;

  initial begin : p_initial_assumption
    Entry_M: assume (observed);
  end

  // always_comb starts once at time zero in the same Active-region scheduling
  // domain as the initial process; their relative execution is not ordered.
  always_comb begin : p_time_zero_writer
    observed = input_i;
  end
endmodule
