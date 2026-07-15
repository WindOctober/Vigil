module same_fact_net_overlap_unsupported (
  output wire conflict_o
);
  // Each concatenation occurrence is a distinct continuous driver path.
  // The two values conflict and therefore require IEEE net resolution.
  assign {conflict_o, conflict_o} = 2'b01;
endmodule
