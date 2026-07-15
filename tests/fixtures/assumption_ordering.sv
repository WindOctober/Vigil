module assumption_ordering (
  input  logic input_i,
  output logic state_o
);
  initial begin
    state_o = input_i;
    AfterAssignment_M: assume (state_o);
  end
endmodule
