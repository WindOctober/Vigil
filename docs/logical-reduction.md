# Checked Logical Reductions

The host binds the original SVA target and temporal premises to Boolean atomic
propositions (APs) on an infinite sampling trace per clock domain. Each AP represents
definite satisfaction of its RTL expression, not four-state SV negation.

## Reduction Contract

A JSON candidate supplies Boolean histories (`name`, `initial`, `update`), a reduced
`target`, and reduced `assumptions`. Each history starts at `initial`, updates
simultaneously at each sample from current APs and pre-update histories, and holds
between samples.

The reduced formulas must be Boolean combinations of `GF` and `FG` state predicates.
nuXmv encodes live histories via native `init`/`next` assignments; Spot encodes the
same transition relation with fresh propositions:

```text
Delta = initial(H) & G(and_h (X h <-> update_h(AP, H)))
```

Total Boolean updates give each AP trace a unique history extension. Target and
premises must each be equivalent to their reduction. Vigil verifies one consequent
conjunct at a time using only its dependency histories, trying related antecedents
first and falling back to the full antecedent on a local mismatch. For hard
equivalences, a candidate may provide `groups.target` or `groups.assumptions`, where
each entry maps 1-based `source` conjuncts to `reduced` conjuncts, covering both sides
exactly once.

When the premises are solely a conjunction of independent, initially true safety
monitors that never recover after failure, Vigil folds them into one `FG env_ok`
monitor before equivalence checking (ordinary fairness events are kept separate;
graphs that explicitly observe an original cell still receive its history).

### Cross-Clock Premises and PSL Export

Cross-clock temporal premises are separate sampling words. For every entry in
`cross_clock_temporal_assumptions`, supply a matching `clock_assumptions` entry with
its exact `clock` label, `assumptions`, optional `histories`, and optional `groups`.
Use only that domain's APs and histories, with history names unique across domains.
The temporal checker checks each word independently; the RTL product advances each
monitor on its own clock edge and enforces all domains' acceptance jointly.

Single-clock SVA sequences export as Spot PSL (`{r}!` for completed matches, `{r}` for
indefinitely viable prefixes, `{r} |-> P` at match endpoints; covering delays,
consecutive Boolean repetitions, `[->1]`, and `throughout` in the linear fragment).
`disable iff` cancels still-viable attempts—including pulses between samples—without
assuming reset stays inactive. Candidates always submit LTL, not PSL.

Only a definitive equivalence result produces a `CheckedReduction` (`SAT` indicates a
logical mismatch, not an RTL counterexample; `reduction_validated` does not imply
`property_proved`).

## Usage

Select the temporal checker with `--nuxmv PATH` or `--spot PATH` (mutually exclusive).
Otherwise Vigil checks `VIGIL_NUXMV_BIN`, `VIGIL_SPOT_BIN`, `nuXmv` on `PATH`, then
`ltlfilt`. Set both environment variables for cross-validation tests (nuXmv 2.1.0 and
Spot 2.16.3).

nuXmv compiles globally launched sequences to symbolic monitors when possible and
expands remaining sequences to future LTL, trying BDD checking first (up to 2 s) and
then IC3 for the rest of the query timeout. Tool errors do not fall back to another
backend.

```sh
source .env
cargo run -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml --describe-logic
cargo run -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml \
  --check-reduction examples/reductions/delay.json
cargo run -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml \
  --propose-reduction --output-dir ../var/reductions
cargo run -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml \
  --prove --output-dir ../var/proofs
cargo run -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml \
  --check-reduction examples/reductions/delay.json --check-proof tests/fixtures/reduced/delay.sva
```

Use `--logic-target NAME` when a case configures multiple targets. `--prove` runs
reduction search and then starts a fresh graph-proof session with the checked
histories and joint environment-to-target clauses. Keep `--output-dir` outside RTL and
tool directories. Replay saved `run/accepted.txt` and `proof.sva` offline with
`--check-reduction` and `--check-proof` (exit 0 = proved, 3 = refuted, 2 = unresolved).

After initial and successor coverage, the liveness checker discharges every reachable
cyclic SCC against each clause's FG/GF and Streett obligations using ranks, WELL
recursion, or activations (see [abstraction-model.md](abstraction-model.md#expressions-and-verification)).
This requires guaranteed progress of the target clock's interval component (and of each
cross-clock temporal premise clock); each other progressing component contributes a
rising-edge justice condition.

## Counterexample Replay

A [lasso certificate](../examples/witnesses/delay-061.sva) sets `vig_clause` with
either symbolic graph edges (`vig_cycle` and optional `vig_prefix`, split into
`;`-separated checkpoint segments) or inline concrete stimuli (`vig_prefix_trace` /
`vig_cycle_trace`). Total route length is capped at 8,192 steps, and each explicit
graph SMT query at 128 steps (concrete trace prefixes do not count toward the 128-step
SMT query cap).

An optional `vig_recurrent="Trap"` attribute (with `vig_cycle`) names a `vig_node`
predicate at cycle entry: replay checks reachable entry (`SAT`) and verifies that
every legal state in `Trap` has a fair bad round back into `Trap` (`UNSAT`). Without
`vig_recurrent`, full closed-cone state equality is enforced across the cycle. With
`vig_prefix_trace`, the prefix executes concretely in Vigil's `Formula` IR without
SMT, pinning the verified entry state for either an SMT `vig_cycle` or a 0-SMT
`vig_cycle_trace`.
