module startup_active_cut(input bit clk);
    bit q, capture;
    always @(posedge clk) q = ~q;
    always @(posedge clk) capture <= q;
endmodule
