module helper_design(input logic clk, input logic [1:0] data);
    logic [1:0] q;
    always_ff @(posedge clk) q <= data;
endmodule
