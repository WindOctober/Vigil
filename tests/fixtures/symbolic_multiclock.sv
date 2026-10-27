module symbolic_multiclock (
    input logic clk_a, clk_b,
    output logic [3:0] out_a, out_b
);
    logic [3:0] a = 4'd2 + 4'd3;
    logic [3:0] b;
    assign out_a = a;
    assign out_b = b;
    always_ff @(posedge clk_a) a <= b;
    always_ff @(negedge clk_b) b <= a;
endmodule
