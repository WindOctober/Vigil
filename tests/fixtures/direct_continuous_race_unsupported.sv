module direct_continuous_race_unsupported (
  input logic input_i
);
  wire observed;
  assign observed = input_i;

  initial begin : p_initial
    Entry_M: assume (observed);
  end
endmodule
