module startup_sequence(input logic clk, rst_n, input logic [3:0] seed);
    logic [3:0] q, a, untouched;
    logic [3:0] declared = 4'd7;
    always_ff @(posedge clk) begin
        if (!rst_n) q <= seed;
        untouched <= untouched;
        declared <= declared;
    end
    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) a <= seed;
endmodule

module startup_decoder(input logic clk, input logic [1:0] data);
    logic [1:0] decoded, sampled;
    always @* decoded = data;
    always_ff @(posedge clk) sampled <= decoded;
endmodule

module startup_internal(input bit clk);
    logic slots [2];
    wire ready = !slots[0];
    wire captured = slots[1];
    always_ff @(posedge clk) begin
        slots[1] <= ready;
        slots[0] <= 1'b1;
    end
endmodule

module startup_proof(input logic clk, rst_n, input logic [3:0] seed);
    logic [3:0] q;
    always_ff @(posedge clk)
        if (!rst_n) q <= seed;
    // Running-only premise; it must not suppress the configured reset prefix.
    always_comb Running: assume (rst_n === 1'b1);
    Live: assert property (@(posedge clk) s_eventually (q <= 4'd10));
endmodule
