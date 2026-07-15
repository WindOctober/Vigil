parameter int UNIT_P = 1;

module unit_reference_unsupported (
  output logic out_o
);
  assign out_o = UNIT_P[0];
endmodule
