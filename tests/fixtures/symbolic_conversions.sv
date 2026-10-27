module symbolic_conversions (
    input logic clk,
    input bit [3:0] numerator, denominator,
    input logic signed [3:0] signed_small,
    input logic [7:0] unsigned_large,
    output logic [3:0] four_result,
    output bit [3:0] two_result,
    output logic [7:0] mixed_result
);
    always_ff @(posedge clk) begin
        four_result <= (numerator / denominator) + numerator;
        two_result <= (numerator / denominator) + numerator;
        mixed_result <= signed_small + unsigned_large;
    end
endmodule
