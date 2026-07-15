module assertion_defaults (
  input logic clk_i,
  input logic rst_ni,
  input logic req_i,
  input logic gnt_i
);
  default clocking cb @(posedge clk_i);
  endclocking
  default disable iff (!rst_ni);

  DefaultControls_A: assert property (
    req_i |-> strong(##[0:$] gnt_i)
  );
endmodule
