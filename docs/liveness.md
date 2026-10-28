# Conditional Liveness

`liveness::prepare` builds the required symbolic frames.
`liveness::verify_progress` accepts the paired design/graph, that system, a trusted
initial relation, and a solver portfolio. It rechecks initial/successor coverage;
an externally supplied proof verdict is never accepted.

The supported target is an explicitly clocked
`@(posedge clk) [disable iff (d)] s_eventually (goal)`, also allowing `negedge`.
Each sampling event starts an eventuality. A source
`assume property (@(posedge clk) s_nexttime 1'b1)` supplies continued sampling
after the first event; it does not require a first event.

This is a sufficient certificate checker, not a general SVA acceptance compiler.
It checks goal sampling alignment and retention between target events. If present,
disable must be provably inactive at settled boundaries and during step evaluation.
Transient unsampled goals and active cancellation are not silently approximated.

After coverage, SMT identifies nodes admitting non-goal states. Structural
reachability is computed through the full graph, including goal nodes, before
finding cyclic goal-avoiding SCCs. These are candidate bad regions, not reachable
RTL counterexamples. Every such SCC needs one complete regional ranking certificate:

```systemverilog
(* vig_rank, vig_region="Waiting" *)
property Distance; 64'(remaining) * 64'd2 + 64'(phase); endproperty
```

Ranks retain their unsigned integral width. All concrete internal non-goal steps
are checked, not just selected abstract edges. Rank values must be known; target
events strictly decrease them, while other internal steps cannot increase them.
Exits and goal states are exempt. Finite unsigned order supplies the lower bound;
bit-vector wraparound remains subject to the checks.

Missing certificates yield `NeedsCertificate`; local violations reject the
certificate, and UNKNOWN remains inconclusive. None is an established RTL bug.
See [coverage](coverage.md), [lfsr.sva](../examples/lfsr.sva), and
[progress.sva](../examples/progress.sva). The LFSR lookup rank is a finite-distance
example, not a scalable rank-synthesis algorithm.
