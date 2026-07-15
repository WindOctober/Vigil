module local_hierarchical_trigger_race_unsupported (
  output logic observed_o
);
  always @* begin : p_local
    logic local_trigger;
    if (local_trigger) begin
    end
    observed_o = 1'b1;
  end

  // A named-block static local can be written through its hierarchical name.
  // Slang excludes this local from the effective always @* sensitivity set, so
  // Vigil must reject the procedure instead of treating it as non-triggering.
  assign p_local.local_trigger = 1'b1;

  initial begin : p_entry
    Entry_M: assume (observed_o);
  end
endmodule
