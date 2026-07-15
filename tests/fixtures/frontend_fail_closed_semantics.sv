module frontend_fail_closed_buffer (
  input  wire in_i,
  output wire out_o
);
  assign out_o = in_i;
endmodule

module frontend_fail_closed_semantics (
  input  logic clk_a,
  input  logic clk_b,
  input  logic set_i,
  input  logic enable_i,
  input  logic data_i,
  output logic racy_q,
  output logic latch_o,
  output logic async_set_q,
  output wire  cycle_a,
  output wire  cycle_b
);
  wire hier_cycle_a;
  wire hier_cycle_b;

  frontend_fail_closed_buffer u_cycle_a (
    .in_i  (hier_cycle_b),
    .out_o (hier_cycle_a)
  );
  frontend_fail_closed_buffer u_cycle_b (
    .in_i  (hier_cycle_a),
    .out_o (hier_cycle_b)
  );

  // Two ordinary processes writing one variable are legal enough to elaborate,
  // but their Active/NBA ordering is not a deterministic Vigil transition.
  always @(posedge clk_a)
    racy_q <= data_i;

  always @(posedge clk_b)
    racy_q <= !data_i;

  // Slang's data-flow analysis reports the inferred latch. Vigil must turn
  // that warning into an explicit unsupported semantic fact.
  always_comb begin
    if (enable_i)
      latch_o = data_i;
  end

  // This is a same-step fixed-point problem, not an acyclic equation network.
  assign cycle_a = cycle_b;
  assign cycle_b = cycle_a;

  // A constant nonzero asynchronous update is a set/control, not reset.
  always_ff @(posedge clk_a or posedge set_i) begin
    if (set_i)
      async_set_q <= 1'b1;
    else
      async_set_q <= data_i;
  end
endmodule
