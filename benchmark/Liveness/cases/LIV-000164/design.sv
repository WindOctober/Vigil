module SEVEN(input clk, input rst, input [13:0] both7seg, output reg[6:0] segment, output reg sig);
	localparam freq = 160000;
	localparam CBITS = 18;

	reg [CBITS-1:0] cnt;
	reg digit_select;

	always @(posedge clk) begin
		if(rst == 1) begin
			cnt = 0;
			digit_select = 0;
			segment = 0;
		end
		if(cnt < freq) begin
			cnt = cnt + 1;
			sig = 0;
		end
		else begin
			sig = 1;
			cnt = 0;
			if(digit_select == 0) begin
				digit_select = 1;
				segment = both7seg[13:7];
			end
			else begin
				digit_select = 0;
				segment = both7seg[6:0];
			end
		end
	end

  // Vigil property: begin
  // RTL source: neuralmc/upstream/Benchmarks/seven_seg_15.sv
  // Property source: neuralmc/upstream/NeurIPS25/Experiments/Liveness/2_seven_seg.py
  // Upstream LTL: LTLSPEC F G (Verilog.SEVEN.rst = FALSE) -> ( (G F (Verilog.SEVEN.digit_select = FALSE)) & (G F (Verilog.SEVEN.digit_select = TRUE)))
  // Upstream SVSpec: (@(posedge clk) s_eventually !rst implies ((s_eventually digit_select) and (s_eventually !digit_select)))
  // Existing LTL translation; equivalence to upstream SVSpec is not established.
  liveness_a: assert property (@(posedge clk)
      (s_eventually always !rst) implies
      ((always s_eventually !digit_select) and
       (always s_eventually digit_select)));
  // Vigil property: end
endmodule
