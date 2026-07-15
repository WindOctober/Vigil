module assertion_semantics (
  input logic clk_i,
  input logic rst_ni,
  input logic req_i,
  input logic gnt_i,
  input logic ready_i,
  input logic stable_mode_i,
  input logic initial_enable_i
);
  // An immediate assumption in an initial procedure belongs only to the
  // initial-state context.
  initial begin
    InitialEnable_M: assume (initial_enable_i);
  end

  // The target samples on posedge clk_i. disable iff asynchronously cancels
  // an evaluation attempt; it is not an environment assumption.
  EventuallyGrant_A: assert property (
    @(posedge clk_i) disable iff (!rst_ni)
    req_i |-> strong(##[0:$] gnt_i)
  );

  // A same/next-step restriction, distinct from temporal fairness.
  StableMode_M: assume property (
    @(posedge clk_i) disable iff (!rst_ni)
    ##1 $stable(stable_mode_i)
  );

  // This is a temporal fairness-style assumption. It must not be normalized
  // into a state invariant.
  ReadyEventually_M: assume property (
    @(posedge clk_i) disable iff (!rst_ni)
    req_i |-> strong(##[0:$] ready_i)
  );

  // The disable condition preempts this sampled assumption, so it is not an
  // unconditional invariant even though the body is a state predicate.
  DisabledState_M: assume property (
    @(posedge clk_i) disable iff (!rst_ni) stable_mode_i
  );
endmodule
