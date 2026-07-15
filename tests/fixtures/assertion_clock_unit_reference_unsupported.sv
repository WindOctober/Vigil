logic unit_clock;
logic unit_enable;

module assertion_clock_unit_reference_unsupported (
  input logic data_i
);
  default clocking cb @(posedge unit_clock iff unit_enable);
  endclocking

  UnitClock_A: assert property (data_i);
endmodule
