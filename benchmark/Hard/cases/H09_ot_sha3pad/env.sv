`include "prim_assert.sv"
bind sha3pad sha3pad_assert_if #(.EnMasking(EnMasking)) cov (.*);
module pad_peer(input logic clk_i,rst_ni,keccak_ready_i, input lc_ctrl_pkg::lc_tx_t lc_escalate_en_i);
  operational: assume property (@(posedge clk_i) rst_ni && lc_escalate_en_i == lc_ctrl_pkg::Off);
  ready_again: assume property (@(posedge clk_i) s_eventually(keccak_ready_i));
endmodule
bind sha3pad pad_peer peer(.*);
