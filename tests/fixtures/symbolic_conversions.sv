module symbolic_conversions (
    input logic clk,
    input bit [3:0] numerator, denominator,
    input logic signed [3:0] signed_small,
    input logic [7:0] unsigned_large,
    output logic [3:0] four_result,
    output bit [3:0] two_result,
    output logic [7:0] mixed_result, widened_unsigned, widened_signed,
    output bit sign_only_unknown
);
    always_ff @(posedge clk) begin
        four_result <= (numerator / denominator) + numerator;
        two_result <= (numerator / denominator) + numerator;
        mixed_result <= signed_small + unsigned_large;
        widened_unsigned <= 8'($unsigned(signed_small));
        widened_signed <= 8'($signed(signed_small[3:0]));
        sign_only_unknown <= $isunknown($signed(numerator / denominator));
    end
endmodule
