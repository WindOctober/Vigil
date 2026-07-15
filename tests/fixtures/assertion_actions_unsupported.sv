module assertion_actions_unsupported (
  input logic clk_i,
  input logic req_i
);
  Action_A: assert property (@(posedge clk_i) req_i)
    else $error("action");
endmodule
