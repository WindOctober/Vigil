module automatic_default_initial_assumption_unsupported;
  initial begin : p_assume
    automatic logic temporary;
    DefaultValue_M: assume (temporary);
  end
endmodule
