module task_unselected_named_property_diagnostic(
  input logic clk_i,
  input logic selected_value_i
);
  property invalid_named_property;
    @(posedge clk_i) undeclared_property_value;
  endproperty

  selected_target: assert property (@(posedge clk_i) selected_value_i);
  unselected_invalid: assert property (invalid_named_property);
endmodule
