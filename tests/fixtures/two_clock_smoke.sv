module two_clock_smoke (
  input  logic clk_a,
  input  logic clk_b,
  input  logic rst_an,
  input  logic rst_bn,
  input  logic in_a,
  output logic a_q,
  output logic b_q
);
  // Domain A owns a_q. Its reset edge is asynchronous to clk_a.
  always_ff @(posedge clk_a or negedge rst_an) begin
    if (!rst_an)
      a_q <= 1'b0;
    else
      a_q <= in_a;
  end

  // Domain B owns b_q. Reading a_q is an explicit A-to-B cross-domain
  // dependency. This fixture intentionally does not model a physical
  // synchronizer, analog setup/hold behavior, or metastability.
  // Reversed order is intentional: reset/clock classification must come from
  // process semantics, never event-list position.
  always_ff @(negedge rst_bn or posedge clk_b) begin
    if (!rst_bn)
      b_q <= 1'b0;
    else
      b_q <= a_q;
  end
endmodule
