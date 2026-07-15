module input_port_race_child (
  input logic input_i
);
  initial begin : p_child_initial
    Entry_M: assume (input_i);
  end
endmodule

module input_port_race_unsupported (
  input logic source_i
);
  input_port_race_child u_child (
    .input_i (source_i)
  );
endmodule
