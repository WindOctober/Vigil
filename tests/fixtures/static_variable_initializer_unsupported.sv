package static_initializer_pkg;
  logic package_q = 1'b0;
endpackage

module static_variable_initializer_unsupported (
  input  logic seed_i,
  output logic observed_o
);
  // Variable declaration initialization is a one-shot pre-process action.
  logic initialized_q = seed_i;

  // The syntactically similar net declaration is a continuous assignment and
  // remains in the supported same-step subset.
  wire net_q = seed_i;

  initial begin : p_static_local
    static logic local_q = seed_i;
  end

  assign observed_o = initialized_q ^ net_q;
endmodule
