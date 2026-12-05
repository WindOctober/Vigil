`include "br_asserts.svh"
module scout_weight #(parameter N=4)(input logic clk,rst,input logic [N-1:0] push_valid,push_ready); localparam int n=2; `BR_ASSERT(service_lane2, push_valid[n] |-> s_eventually (push_ready[n] || !push_valid[n]))
endmodule
bind br_flow_mux_weighted_rr scout_weight #(.N(NumFlows)) sc(.*);
