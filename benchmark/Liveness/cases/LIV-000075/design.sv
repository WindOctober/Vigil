module GRAY #(localparam CBITS = 18) (input clk, input rst, output reg [CBITS-1:0] gray_c, output reg sig, output reg flg);
  reg [CBITS-1:0] cnt;
  assign sig = (cnt == 0) & ~rst;
  assign flg = (cnt >= 0);
  always@(posedge clk, posedge rst) begin
    if (rst)
      cnt <= 0;
    else begin
      cnt <= cnt + 1;
      gray_c = (cnt) ^ ((cnt) >> 1);
    end
  end

  // Vigil property: begin
  // RTL source: neuralmc/upstream/Benchmarks/gray_11.sv
  // Property source: neuralmc/upstream/NeurIPS25/Experiments/Liveness/3_gray.py
  // Upstream LTL: LTLSPEC F G (Verilog.GRAY.rst = FALSE) -> G F (Verilog.GRAY.sig = TRUE & F Verilog.GRAY.sig = FALSE)
  // Upstream SVSpec: (@(posedge clk) s_eventually !rst implies ((s_eventually sig) and (s_eventually !sig)))
  // Observe reset assertions between rising edges as well as at the sampling edge.
  bit reset_seen;
  always @(posedge clk or posedge rst)
    reset_seen <= rst;

  liveness_a: assert property (@(posedge clk)
      (s_eventually always !(rst || reset_seen)) implies
      (always s_eventually (sig and s_eventually !sig)));
  // Vigil property: end
endmodule
