# Checked logical reductions

The host binds the original SVA target and temporal premises to Boolean
propositions on one infinite sampling trace. Each AP means definite satisfaction
of its RTL expression, not four-state SV negation. The agent cannot change
these bindings, the clock, initialization, or source assumptions.

A JSON candidate supplies Boolean histories (`name`, `initial`, `update`),
a reduced `target`, and reduced `assumptions`. A history's initial value and
simultaneous update define exactly what it remembers from prior samples.
Updates may read current APs and current histories, never future values.

The reduced formulas must be Boolean combinations of GF/FG state predicates.
The checker retains the histories as fresh propositions and constructs:

```text
Delta = initial(H) & G(and_h (X h <-> update_h(AP, H)))
```

Total Boolean updates give each original AP trace exactly one history extension.
For the target and premises separately, Spot must establish UNSAT for both
`Delta & original & !reduced` and `Delta & reduced & !original`.
**Note:** This encoding uses Spot's future-LTL checker instead of requiring a
past-LTL solver. It checks the use of memory against the original contract on
every trace, not the meaning suggested by a variable name. Errors or timeouts
never certify a reduction.

Only successful checks create a `CheckedReduction`. Its monitor updates at
the bound sampling event and holds otherwise. GF/FG clauses feed subsequent
abstraction and ranking checks. `reduction_validated` is not `property_proved`;
SAT indicates a logical mismatch, not a concrete RTL counterexample.

## Usage

Install [Spot](https://spot.lre.epita.fr/install.html) and set `VIGIL_SPOT_BIN`
to the installed `ltlfilt` executable in the ignored `.env` (tested with
2.16.3). The CLI also accepts `--spot /path/to/ltlfilt`. Spot and the SMT
solvers are trusted dependencies; checking uses infinite-word semantics.

```sh
source .env
cargo run -- --case benchmark/Liveness/cases/LIV-000053/case.json --describe-logic
cargo run -- --case benchmark/Liveness/cases/LIV-000053/case.json \
  --check-reduction examples/reductions/delay.json
cargo run -- --case benchmark/Liveness/cases/LIV-000053/case.json \
  --propose-reduction --output-dir ../var/reductions
cargo run -- --case benchmark/Liveness/cases/LIV-000053/case.json \
  --prove --output-dir ../var/proofs
cargo run -- --case benchmark/Liveness/cases/LIV-000053/case.json \
  --check-reduction examples/reductions/delay.json --check-proof tests/fixtures/reduced/delay.sva
```

Codex uses its local configuration. Candidates and feedback remain in the run
directory; the host rechecks the final candidate. Use `--logic-target NAME`
when a case selects several assertions.

`--prove` resumes the reduction's Codex thread with the checked histories and
joint environment-to-target clauses. The graph can read a history through a
one-bit `vig_observe="history", vig_of="name"` declaration. Replay the saved
`run/accepted.txt` and `proof.sva` with `--check-reduction` and `--check-proof`;
no agent is used during replay.

After initial and successor coverage, the checker excludes the negation of each
clause in every reachable cyclic SCC. On a bad suffix, all FG restrictions
hold at every sample. An obligatory recurrent sampled event must either be
impossible in the SCC or strictly decrease a known unsigned rank that never
increases on its internal suffix steps. Without a justice literal, the event is
the sample itself. This sufficient rule requires guaranteed infinite sampling
(one advancing time base); failure to find a rank is not an RTL counterexample.

`disable iff` cancels active assertion attempts; it does not assume reset stays
inactive. A reset pulse between samples can cancel an attempt even if reset is
inactive at the next sample. Vigil rejects cases where it cannot model cancellation.

## Counterexample replay

A [lasso certificate](../examples/witnesses/delay-061.sva) uses module attributes
`vig_clause` and `vig_cycle`, with optional `vig_prefix`. Each path is an ordered,
comma-separated list of edge names, one per global step. The checker searches
for a single legal RTL execution from the configured startup that repeats the
full product state and violates the selected joint clause on the sampled loop.
Replay uses `--check-reduction` and `--check-proof`: exit 0 means proved, 3
means refuted, and 2 means not established. An infeasible candidate is not a
proof. This rule checks explicit paths, not compressed reachability summaries.

An optional module attribute `vig_recurrent="Trap"` names a `vig_node`
predicate at cycle entry. Instead of requiring identical end states, the checker
requires a reachable entry (SAT) and no entry in the region without a legal bad
round back into it (UNSAT). Choices may depend on the entry; the same round
must satisfy all sampling and fairness obligations. Without `vig_recurrent`, full
state equality remains the default. Both modes bound the explicit route to 128
global steps, not the number of times the cycle may repeat.
