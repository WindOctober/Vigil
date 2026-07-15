module net_declaration_assignment_supported (
  input  logic data_i,
  output logic data_o
);
  wire observed = data_i;
  assign data_o = observed;
endmodule
