module always_comb_assertion_read_before_write_unsupported (
  input logic input_i
);
  logic observed;

  always_comb begin : p_assertion_preentry
    PreEntry_M: assume (observed);
    observed = input_i;
  end
endmodule
