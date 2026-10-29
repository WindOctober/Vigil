module task_targets(input bit clk);
    ClockProgress_M: assume property (@(posedge clk) s_nexttime 1'b1);
    bit q = 0;
    always_ff @(posedge clk) q <= ~q;
    Recurrence_A: assert property (@(posedge clk) s_eventually (q == q));
    Safety_A: assert property (@(posedge clk) q == 0);
endmodule
