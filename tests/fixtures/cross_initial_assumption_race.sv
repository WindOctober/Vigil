module cross_initial_assumption_race (
  input logic input_i
);
  logic state;

  // Both initial processes enter the Active region without a defined order.
  initial state = input_i;
  initial begin
    RacyEntry_M: assume (state);
  end
endmodule
