module initial_procedural_writes_unsupported (
  input  logic data_i,
  output logic blocking_o,
  output logic nonblocking_o
);
  initial begin : p_initial_writes
    blocking_o = data_i;
    nonblocking_o <= data_i;
  end
endmodule
