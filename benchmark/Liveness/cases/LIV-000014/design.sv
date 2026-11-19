module BLINK #(localparam CBITS = 18) (input clk, input rst, output reg led, output reg flg);
    reg [CBITS-1:0] cnt;
    reg mode;
    always@(posedge clk, posedge rst) begin
        if (rst) begin
            cnt <= 0;
            mode <= 0;
        end
        else begin
            cnt <= cnt + 1;
            if (cnt == 0)
                mode <= ~mode;
            flg = (cnt == 0);
            led = mode;
        end       
    end

  // Vigil property: begin
  // RTL source: neuralmc/upstream/Benchmarks/blink_11.sv
  // Property source: neuralmc/upstream/NeurIPS25/Experiments/Liveness/1_blink.py
  // Upstream LTL: LTLSPEC F G (Verilog.BLINK.rst = FALSE) -> G F (Verilog.BLINK.led = TRUE)
  // Upstream SVSpec: (@(posedge clk) s_eventually !rst -> led)
  // Observe reset assertions between rising edges as well as at the sampling edge.
  bit reset_seen;
  always @(posedge clk or posedge rst)
    reset_seen <= rst;

  liveness_a: assert property (@(posedge clk)
      (s_eventually always !(rst || reset_seen)) implies (always s_eventually led));
  // Vigil property: end
endmodule