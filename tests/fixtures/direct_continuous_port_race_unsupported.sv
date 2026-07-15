module direct_continuous_port_race_child (
  input  logic input_i,
  output wire  output_o
);
  assign output_o = input_i;
endmodule

module direct_continuous_port_race_unsupported (
  input logic input_i
);
  wire port_q;

  direct_continuous_port_race_child u_child (
    .input_i  (input_i),
    .output_o (port_q)
  );

  initial begin : p_initial
    Entry_M: assume (port_q);
  end
endmodule
