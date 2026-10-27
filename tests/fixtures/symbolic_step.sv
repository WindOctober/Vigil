module symbolic_step (
    input logic clk, rst_n, enable,
    input logic [3:0] data,
    output logic [3:0] q, previous, combinational
);
    logic [3:0] next_value;
    always_comb begin
        next_value = q + 4'd1;
        if (!enable)
            next_value = q;
        combinational = next_value ^ data;
    end
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            q <= 4'd0;
            previous <= 4'd0;
        end else begin
            q <= next_value;
            previous <= q;
            if (enable && data == 4'd15)
                q <= data;
        end
    end
endmodule
