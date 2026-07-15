module trigger_only_sensitivity_race_unsupported (
  output logic observed_o
);
  wire trigger;
  assign trigger = 1'b1;

  always @* begin : p_trigger_only
    // This read controls no assignment, but IEEE implicit sensitivity still
    // includes it and the time-zero continuous update triggers the procedure.
    if (trigger) begin
    end
    observed_o = 1'b1;
  end

  initial begin : p_entry
    Entry_M: assume (observed_o);
  end
endmodule
