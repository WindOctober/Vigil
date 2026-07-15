module automatic_default_concurrent_assertion_unsupported (
  input logic trigger_i
);
  always_comb begin : p_check
    automatic logic temporary;
    DefaultValueConcurrent_A: assert property (@(posedge trigger_i) temporary);
  end
endmodule
