module top(input clk, input up, down);
    reg [4:0] counter = 0;

    always @(posedge clk) begin
        if (up && counter != 10)
            counter <= counter + 1;
        if (down && counter != 0)
            counter <= counter - 1;

        assert property (counter != 15);
        eventually_counter_15_A: assert property (s_eventually counter == 15);
    end
endmodule
