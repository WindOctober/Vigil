module output_port_repeated_lvalue_child (
  output logic [1:0] out_o
);
  always_comb out_o = 2'b01;
endmodule

module output_port_repeated_lvalue_unsupported (
  output wire conflict_o
);
  // An output connection is an implicit continuous assignment. Each output
  // bit drives the same parent net, so the two lvalue occurrences require net
  // resolution even though their stable root symbol is identical.
  output_port_repeated_lvalue_child u_child (
    .out_o({conflict_o, conflict_o})
  );
endmodule
