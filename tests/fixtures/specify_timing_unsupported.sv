module specify_timing_unsupported (
  input  wire data_i,
  output wire data_o
);
  assign data_o = data_i;

  specify
    (data_i => data_o) = 1;
  endspecify
endmodule
