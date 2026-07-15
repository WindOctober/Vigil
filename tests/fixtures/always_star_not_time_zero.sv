module always_star_not_time_zero (
  input  logic data_i,
  output logic observed_o
);
  initial begin : p_entry
    Entry_M: assume (observed_o);
  end

  // Unlike always_comb, an ordinary always @* waits for a sensitivity event
  // and has no automatic time-zero execution.
  always @* begin : p_update
    observed_o = data_i;
  end
endmodule
