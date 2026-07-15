module net_declaration_assignment_unsupported (
  input logic input_i
);
  wire observed = input_i;
  wire cycle_a;
  wire cycle_b = cycle_a;
  assign cycle_a = cycle_b;

  initial begin : p_initial
    Entry_M: assume (observed);
  end
endmodule
