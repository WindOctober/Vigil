module coverage_toggle(input bit clk, input bit enable);
    bit q = 0;
    wire gate = enable;
    always_ff @(posedge clk)
        if (enable) q <= ~q;
`ifdef COVERAGE_ENV_DISABLED
    always_comb Disabled: assume (!enable);
`endif
`ifdef COVERAGE_ENV_SAMPLED
    Disabled: assume property (@(posedge clk) !enable);
`endif
`ifdef COVERAGE_ENV_FALSE
    always_comb Impossible: assume (1'b0);
`endif
endmodule
