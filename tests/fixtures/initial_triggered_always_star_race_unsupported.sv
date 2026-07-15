module initial_triggered_always_star_race_unsupported (
  output logic observed_o
);
  wire seed;
  assign seed = 1'b1;

  initial begin : p_entry
    Entry_M: assume (observed_o);
  end

  // No automatic startup execution: the continuous seed update is the real
  // time-zero sensitivity event that triggers this procedure.
  always @* begin : p_triggered
    observed_o = seed;
  end
endmodule
