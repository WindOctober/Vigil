module analysis_always(output logic a);
  always a = ~a;
endmodule

module analysis_uwire(input wire a, b, output uwire y);
  assign y = a;
  assign y = b;
endmodule

module analysis_clock(input logic clk, rst, req, ack);
  A: assert property (@(posedge clk) disable iff ($rose(rst)) req |=> ack);
endmodule

module analysis_clock_explicit(input logic clk, rst, req, ack);
  A: assert property (@(posedge clk)
    disable iff ($rose(rst, @(posedge clk))) req |=> ack);
endmodule
