module symbolic_expressions (
    input logic clk,
    input logic [1:0] condition,
    input logic signed [3:0] data,
    input logic [2:0] index,
    output logic q_if,
    output logic [3:0] q_ternary,
    output bit [7:0] q_cast,
    output logic q_select
);
    always @(posedge clk) begin : step
        automatic logic signed [3:0] temporary;
        temporary = data;
        temporary += 4'sd1;
        if (condition)
            q_if <= 1'b1;
        else
            q_if <= 1'b0;
        q_ternary <= condition ? 4'bz010 : 4'bz000;
        q_cast <= 8'(temporary);
        q_select <= data[index];
    end
endmodule
