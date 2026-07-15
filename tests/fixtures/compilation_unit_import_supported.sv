import std::process;
import std::*;
;

module compilation_unit_import_supported (
  input  logic data_i,
  output logic data_o
);
  always_comb data_o = data_i;
endmodule
