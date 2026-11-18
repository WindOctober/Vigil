If a bad SCC appears concrete, you may submit a counterexample in the same
candidate.txt instead of refining a rank. Add witness attributes to the proof
module alongside its fixed scope and target, for example:

    (* vig_clause="clause-001", vig_cycle="LowHold,Rise,HighHold,Fall" *)

Use a clause name from the joint plan (clause-001, clause-002, ... in the order
shown). Each comma-separated name selects one graph edge for one global phase
step, not one sample. Omit `vig_prefix` for an empty prefix; the cycle must close. Use edge guards and node
predicates to select desired input values, e.g. rst === 1'b0. A single node
and a repeated edge are sufficient when no finer partition is useful. No
coverage or ranking is required. By default the entire concrete state must
repeat. Alternatively add `vig_recurrent="Trap"` to the module, naming a
`vig_node` predicate (possibly the cycle entry itself). The prefix must reach
the region at cycle entry, and **every** legal entry in it must admit a round
following the listed edges back into the region. The checker chooses inputs;
both modes require sampling, fairness and violation on the same cycle.
A rejected certificate is inconclusive.
Replay either kind of certificate with --check-reduction and --check-proof.
