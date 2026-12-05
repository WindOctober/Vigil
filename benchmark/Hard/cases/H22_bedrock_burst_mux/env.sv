module burst_monitor #(parameter int N = 4, W = 8)(input logic clk, rst, pop_ready,
    input logic [N-1:0] push_valid, push_last, push_ready, input logic [N-1:0][W-1:0] push_data);
  sink_ready: assume property (@(posedge clk) disable iff (rst) s_eventually pop_ready);
  for (genvar i = 0; i < N; i++) begin : lane
    stable_offer: assume property (@(posedge clk) disable iff (rst)
        push_valid[i] && !push_ready[i] |=> push_valid[i] && $stable({push_data[i],push_last[i]}));
    // Finite bursts: promise only to OFFER the last beat, never to win the arbiter.
    tail_offered: assume property (@(posedge clk) disable iff (rst)
        push_valid[i] && push_ready[i] && !push_last[i] |=> s_eventually (push_valid[i] && push_last[i]));
  end
  serve_lane_2: assert property (@(posedge clk) disable iff (rst)
      push_valid[2] |-> s_eventually (push_valid[2] && push_ready[2]));
endmodule
bind br_flow_burst_mux_lru_stable burst_monitor #(.N(NumFlows), .W(Width)) m(.*);
