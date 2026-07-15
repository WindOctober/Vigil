module compilation_unit_declaration_unsupported (
  output logic q
);
endmodule

// This initializer is unreferenced by ordinary source expressions but still
// executes before processes start and writes known elaborated top state.
function automatic logic initialize_q();
  compilation_unit_declaration_unsupported.q = 1'b1;
  return 1'b0;
endfunction

logic unused_unit_value = initialize_q();
logic unit_value_without_initializer;
