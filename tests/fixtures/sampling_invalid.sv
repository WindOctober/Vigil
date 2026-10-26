module sampling_invalid_disable(input logic clk, rst_n, a);
  A: assert property (@(posedge clk) disable iff ($rose(rst_n)) a);
endmodule

module sampling_invalid_event(input logic clk, a);
  A: assert property (@(posedge clk iff $rose(a)) a);
endmodule
