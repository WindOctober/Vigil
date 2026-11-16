module step_blocking(input logic clk, d, output logic q);
    always @(posedge clk) q = d;
endmodule

module step_latch_feedback(input logic enable, output logic q);
    always_comb if (enable) q = ~q;
endmodule

module step_initial(output logic q);
    initial q <= 1'b0;
endmodule

module step_derived_clock(input logic clk, d, output logic q);
    wire internal_clock = ~clk;
    always @(posedge internal_clock) q <= d;
endmodule

module step_partial(input logic clk, d, output logic [1:0] q);
    always @(posedge clk) q[0] <= d;
endmodule

module step_multiwriter(input logic a, b, d, output logic q);
    always @(posedge a) q <= d;
    always @(posedge b) q <= ~d;
endmodule

module step_array(input logic clk, d, output logic q);
    logic mem [0:3];
    always @(posedge clk) q <= mem[0] ^ d;
endmodule
