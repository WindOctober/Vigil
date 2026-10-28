module sampled_environment(input logic clk, enable);
    Enabled: assume property (@(posedge clk) enable);
endmodule

module persistent_environment(input logic clk, enable);
    always_comb Enabled: assume (enable);
endmodule

module initial_environment(input logic enable);
    initial Enabled: assume (enable);
endmodule

module progress_environment(input logic clk, other, enable);
    Progress: assume property (@(posedge clk) s_nexttime 1'b1);
    Target: assert property (@(posedge clk) s_eventually enable);
    OtherTarget: assert property (@(posedge other) s_eventually enable);
endmodule

module unsupported_temporal_environment(input logic clk, enable);
    A: assume property (@(posedge clk) enable |=> enable);
endmodule

module disabled_environment(input logic clk, enable);
    A: assume property (@(posedge clk) disable iff (!enable) enable);
endmodule

module conditional_environment(input logic enable);
    always_comb if (enable) assume (1'b0);
endmodule

module action_environment(input logic enable);
    always_comb assume (enable) else $error;
endmodule
