module pad_epoch(input logic clk_i,rst_b,zeroize);
  live_epoch: assume property (@(posedge clk_i) rst_b && !zeroize);
endmodule
bind abr_sha3pad pad_epoch peer(.*);
