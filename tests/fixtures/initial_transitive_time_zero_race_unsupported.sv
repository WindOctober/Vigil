module initial_transitive_time_zero_race_child (
  input  logic input_i,
  output logic child_o
);
  always_comb begin : p_time_zero_writer
    child_o = input_i;
  end
endmodule

module initial_transitive_time_zero_race_unsupported (
  input logic input_i
);
  wire port_value;
  wire observed;

  // The unordered always_comb write reaches observed through both an output
  // port's implicit continuous assignment and an explicit continuous assign.
  initial begin : p_initial_assumption
    Entry_M: assume (observed);
  end

  initial_transitive_time_zero_race_child u_child (
    .input_i(input_i),
    .child_o(port_value)
  );
  assign observed = port_value;
endmodule
