module skdecode_ctrl_progress(input wire clk, reset_n, zeroize, skdecode_enable, skdecode_done, s1_done, s2_done, t0_done, s1s2_valid, t0_valid);
// The write-side drain barriers require gaps in the unpacker valid streams.
  s12_drain: assume property (@(posedge clk) disable iff (!reset_n || zeroize) s_eventually !s1s2_valid);
  t0_drain: assume property (@(posedge clk) disable iff (!reset_n || zeroize) s_eventually !t0_valid);
  // Phase-done flags are sticky until reset/zeroize: only a fresh decode is a start.
  fresh_decode_finishes: assert property (@(posedge clk) disable iff (!reset_n || zeroize)
      skdecode_enable && skdecode_done && !s1_done && !s2_done && !t0_done |=>
          s_eventually (skdecode_done && s1_done && s2_done && t0_done));
endmodule

bind skdecode_ctrl skdecode_ctrl_progress progress (.*);
