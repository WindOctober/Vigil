module DELAY (input clk, input rst, output reg sig ,output reg err, output reg flg);
  localparam N = 200000;
  localparam CBITS = 18;
  reg [CBITS-1 :0] cnt;
  assign sig = (cnt >= N);
  assign err = (cnt > N);
  assign flg = (cnt < N);
  always @(posedge clk) begin
    if (rst || cnt >= N) cnt <= 0;
    else cnt <= cnt + 1; 
  end

  // Vigil property: begin
  // RTL source: neuralmc/upstream/Benchmarks/delay_15.sv
  // Property source: neuralmc/upstream/NeurIPS25/Experiments/Liveness/1_delay.py
  // Upstream LTL: LTLSPEC F G (Verilog.DELAY.rst = FALSE) -> G F (Verilog.DELAY.sig = TRUE)
  // Upstream SVSpec: (@(posedge clk) s_eventually !rst -> sig)
  // Existing LTL translation; equivalence to upstream SVSpec is not established.
  liveness_a: assert property (@(posedge clk)
      (s_eventually always !rst) implies (always s_eventually sig));
  // Vigil property: end
endmodule