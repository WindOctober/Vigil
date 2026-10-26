module lowering_loop(input logic [7:0] a, output logic [7:0] q);
  always_comb begin
    for (int k = 0; k < 8; k++) q[k] = a[k];
  end
endmodule

module lowering_inactive(input logic a, output wire q);
  if (0) begin : unused
    logic [7:0] x;
    always_comb for (int k = 0; k < 8; k++) x[k] = a;
  end
  assign q = a;
endmodule

module lowering_random(output logic [31:0] q);
  initial q = $random;
endmodule

module lowering_promoted(input logic [15:0] a, output logic [3:0] q);
  always_comb q += a;
endmodule

module lowering_procedural(input logic clk, enable, a);
  always @(posedge clk) if (enable) assert property (a);
endmodule

module lowering_default(input logic clk, rst_n, a);
  default disable iff (!rst_n);
  assert property (@(posedge clk) a);
endmodule

module lowering_task;
  task unused();
  endtask
endmodule
