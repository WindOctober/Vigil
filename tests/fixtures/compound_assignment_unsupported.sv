module compound_assignment_unsupported (
  input  logic [3:0] increment_i,
  output logic [3:0] value_o
);
  always @* begin : p_compound
    value_o += increment_i;
  end
endmodule
