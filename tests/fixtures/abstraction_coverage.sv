module coverage_toggle(input bit clk, input bit enable);
    bit q = 0;
    wire gate = enable;
    always_ff @(posedge clk)
        if (enable) q <= ~q;
endmodule
