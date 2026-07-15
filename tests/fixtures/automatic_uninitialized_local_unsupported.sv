module automatic_uninitialized_local_unsupported (
  input  logic clk_i,
  input  logic enable_i,
  input  logic data_i,
  output logic partial_q,
  output logic initialized_q
);
  always_ff @(posedge clk_i) begin : p_partial
    automatic logic temporary;
    if (enable_i)
      temporary = data_i;
    partial_q <= temporary;
  end

  // An explicit initializer is an ordered per-entry blocking assignment and
  // remains supported. This also checks that rejection is owner-scoped.
  always_ff @(posedge clk_i) begin : p_initialized
    automatic logic temporary = data_i;
    initialized_q <= temporary;
  end
endmodule
