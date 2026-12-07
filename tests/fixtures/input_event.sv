module event_monitor(input logic clk, rst_n, d, output logic q);
    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) q <= 0; else q <= d;
endmodule

module input_event(input logic clk, reset_n, zeroize, d, output logic via_port, inline_q);
    event_monitor m(.clk(clk), .rst_n(reset_n && !zeroize), .d(d), .q(via_port));
    always_ff @(posedge clk or negedge (reset_n && !zeroize))
        if (!(reset_n && !zeroize)) inline_q <= 0; else inline_q <= d;
endmodule
