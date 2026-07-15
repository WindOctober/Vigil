module automatic_default_comb_assertion_unsupported (
  input logic trigger_i
);
  always_comb begin : p_check
    automatic logic temporary;
    DefaultValue_A: assert (temporary || trigger_i);
  end
endmodule
