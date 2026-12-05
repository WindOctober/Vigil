module vc_scout_peers(input logic clk,rst,pop_receiver_in_reset,input logic [3:0][2:0] credit_initial, input logic [3:0] push_valid, pop_credit);
 // Default PopCreditMaxChange=1. With MaxCredit=7 the 3-bit range is automatic.
 quiet_reset: assume property (@(posedge clk) rst || pop_receiver_in_reset |-> push_valid=='0 && pop_credit=='0);
 init_hold: assume property (@(posedge clk) rst || pop_receiver_in_reset |-> $stable(credit_initial));
 // Explicit post-reset operating scenario, excluding a permanently reset peer.
 run_peer: assume property (@(posedge clk) !rst |-> !pop_receiver_in_reset);
endmodule
bind br_credit_sender_vc vc_scout_peers peers(.*);
