module control_dependencies (
  input  logic [1:0] select_i,
  input  logic       valid_i,
  input  logic [7:0] when_true_i,
  input  logic [7:0] when_false_i,
  output logic [7:0] selected_o,
  output logic       accepted_o
);
  // select_i and valid_i induce control dependencies in addition to the
  // ordinary data dependencies from the branch expressions.
  always_comb begin
    automatic logic [7:0] local_true = when_true_i;
    if (select_i)
      selected_o = local_true;
    else
      selected_o = when_false_i;

    accepted_o = 1'b0;
    if (valid_i && select_i)
      accepted_o = 1'b1;
  end
endmodule
