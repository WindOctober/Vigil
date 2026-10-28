module progress(input bit clk, input bit rst_n);
    bit [1:0] q = 0;
    always_ff @(posedge clk) q <= q + 1'b1;
    Goal_A: assert property (@(posedge clk) disable iff (!rst_n) s_eventually (q == 0));
endmodule

module transient_goal(input bit clk, input bit other);
    bit q = 0;
    always_ff @(posedge other) q <= ~q;
    Goal_A: assert property (@(posedge clk) s_eventually q);
endmodule

module clock_value_goal(input bit clk);
    bit q = 0;
    always_ff @(posedge clk) q <= ~q;
    Goal_A: assert property (@(posedge clk) s_eventually (clk == 0));
endmodule

module trivial_goal(input bit clk);
    bit q = 0;
    always_ff @(posedge clk) q <= ~q;
    Goal_A: assert property (@(posedge clk) s_eventually (q == q));
endmodule

module eventual_bad_suffix(input bit clk);
    bit q = 1;
    always_ff @(posedge clk) q <= 0;
    Goal_A: assert property (@(posedge clk) s_eventually q);
endmodule

module expression_progress(input bit clk);
    bit [23:0] remaining = 7;
    bit phase = 0;
    always_ff @(posedge clk) begin
        remaining <= remaining == 0 ? 24'd7 : remaining - 24'd1;
        phase <= ~phase;
    end
    Goal_A: assert property (@(posedge clk) s_eventually (remaining == 0));
endmodule

module alternating_bad(input bit clk);
    bit q = 0;
    always_ff @(posedge clk) q <= ~q;
    Goal_A: assert property (@(posedge clk) s_eventually (q != q));
endmodule
