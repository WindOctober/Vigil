module stateful_system_function_unsupported (
  input  logic clk_i,
  input  logic rst_ni,
  input  logic req_i,
  output logic random_o
);
  default disable iff ($urandom());

  always_comb begin
    random_o = $urandom();
  end

  Stable_A: assert property (
    @(posedge clk_i) disable iff (!rst_ni) $stable(req_i)
  );

  RandomPredicate_A: assert property (
    @(posedge clk_i) disable iff (!rst_ni) $urandom()
  );

  DefaultRandomDisable_A: assert property (
    @(posedge clk_i) req_i
  );
endmodule
