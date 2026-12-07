# Proof Reference

Submit one annotated SystemVerilog module wrapper in `candidate.txt`. The wrapper adds no hardware; Slang binds its expressions in the fixed `vig_scope` instance and checks them against the fixed RTL and `vig_target`.

```systemverilog
(* vig_scope = "controller", vig_target = "Goal" *)
module ControllerProof;
    (* vig_node, vig_initial *) property Idle; count == 0; endproperty
    (* vig_node *)              property Busy; count != 0; endproperty
    (* vig_edge, vig_from = "Idle", vig_to = "Busy" *) property Start; enable; endproperty
endmodule
```

## Graph syntax and timing

Give each property one role and a unique name. Mark at least one node `vig_initial` (except for a trace-only cycle). Nodes may overlap; cycles and parallel edges are legal. Self-loops are never implicit. A `vig_require` property must be constant one-bit `1` at load time. Nodes, guards, lemmas, invariants, and activations are side-effect-free 1-bit expressions: only definite `1` holds.

A `vig_edge` denotes **one global step**, not one target sample: `from(pre) && guard(pre) && step && to(post)`. `vig_transitions="T0"` selects transition IDs; omitted or `"*"` selects all, `"none"` selects none. Guards partition abstract steps; they do not constrain the RTL.

- See `clocking` in `../../rtl/index.json`. Every scheduled clock cycles through phases `0,1,2,3`: levels `0,0,1,1`. Advance `1→2` rises, `3→0` falls; the other two advances hold level. One period takes four advances of that clock. At least one clock advances per global step; others may pause.
- Non-async inputs hold on clock edges and when an async event input toggles. A clock-owned input with `change_phase` can change only on an advance from that phase; unassigned inputs hold on any clock edge. `rate_inputs` hold except on their `rate_edges` (default posedge): sampling and Active execution read the old value, then the new value commits alongside the DUT flops.
- Async event inputs can toggle on non-edge advances only. Declared resets stay inactive after startup in `reset_mode="locked"` (default); `"dynamic"` permits normal input changes. See `../../rtl/obligation.txt` for initialization policy and `../../rtl/startup.json` for the startup sequence, when present.

Use integral operations, selections, concatenation, replication, casts, `$isunknown`, `$countones`, `$onehot`, `$onehot0`, `$clog2`, record fields, and read-only hierarchical paths (including generated instances; grep `../../rtl/signals.tsv` for exact elaborated paths, array bounds, and struct fields). RTL macros, RTL function calls, assignments, and `disable iff` are not certificate expressions. The only temporal expression is gated `$past`, e.g. `$past(data, 1, hit, @(posedge clk))`: depth `1..8`, explicit clock, RTL operand and gate. Unmatched steps hold; before enough hits, the default sampled value applies.

Module controls: `vig_smt_seconds=10` sets the per-query budget (`5..45`, capped by host); `vig_inspect_smt` saves replayable SMT queries in `../../queries/`.

## Read-only observations

Declare an unsigned integral with `vig_observe="kind", vig_of="name"`. It reads the pre-state in guards and source nodes, the post-state in destination nodes, and the corresponding boundary in lemma and rank checks.

| Kind | Binding and meaning |
| --- | --- |
| `history` | 1 bit; reduction history in `proof-task.json`. Starts at `initial`, updates simultaneously from pre-state APs and histories at target samples, holds otherwise. |
| `cancel_history` | 1 bit; accumulator for a listed `cancelN_since`, initially zero. Latches pulses between samples. A sample includes the current disable, then clears the stored bit. |
| `sampled_operand` | Previous sampled operand of a `$stable`/`$changed`/`$rose`/`$fell` AP; use the exact unsigned 4-state packed width from `graph_histories` in `source-bindings.json`. |
| `clock_phase` | 2 bits; scheduler phase of the named clock. |
| `clock_gap` | Child clock's reference-edge counter; use the width in `clock_observations` (`32 - max_edges.leading_zeros()`). |
| `schedule_before` | `bit`, `vig_of="A:B"`; process A precedes B in a reported racing cluster. Edge guards only. |
| `local_var` | Frozen property-local variable; match the type in `local_vars`. |

## Lemmas, invariants and coverage

- `vig_lemma` checks `initial && deps(pre) => L(pre)`, then preservation: assuming dependencies and persistent assumptions on both boundaries, `L(pre)`, environment, and transition, prove `L(post)`. Use `vig_rule="implication"` for algebraic consequences: `deps => L` on each boundary without initialization or transition.
- `vig_using="A,B"` names strictly earlier lemmas on a lemma (default none). On the module it sets defaults for coverage and progress; a node, edge, or rank may override them (`vig_using=""` selects none). Chain small facts instead of bundling unrelated invariants in one preservation query.
- Initial coverage: every initial state must satisfy an initial node, using its lemmas in pre only. Successor coverage: for each source node, assuming its lemmas on both boundaries, persistent assumptions, environment and transition, some outgoing guard(pre) and destination(post) must hold. A failed local step need not be reachable.
- `vig_invariant, vig_on="A,B"` strengthens the named nodes at both boundaries; initial and successor coverage check the strengthening.

## Progress on a cyclic component (SCC)

- Each `unit_suffix` predicate restricts internal steps at target samples (`!sample || p(pre)`). Non-samples impose no suffix test and cannot witness a `GF` event.
- `vig_rank, vig_region="A,B"` must cover **every node** of the SCC. Use an unsigned integral expression; cast signed results, e.g. `int unsigned'($countones(x))`. Append lower-significance components in declaration order with `vig_rank_part, vig_on="RankName"`. Every component must be known on both boundaries. Rank lemmas apply in pre and post.
- A rank must not increase on any admitted step. Strict descent on a required `GF` event suffices. Alternatively **WELL** restricts to equal-rank steps and recursively discharges each surviving cyclic subcomponent, possibly using other ranks or fairness events.
- `vig_activation, vig_on="RankName"` supplies a 1-bit strict-descent condition at target samples; otherwise the rank must not increase. The checker restricts to suffixes without sampled activation and must discharge each remaining cyclic component.
- A `streett_assumptions` entry is excluded only if every branch is excluded. A `GF` branch adds its events to justice; an `FG` branch restricts sampled internal edges in pre. A sole surviving branch is forced.

## Ghost state and pure helpers

`vig_ghost` declares deterministic proof-only storage. Provide one `vig_ghost_init` and one `vig_ghost_next`, each with `vig_on="name"`. Init reads RTL and earlier ghosts; next reads all pre-state ghosts simultaneously. Default `vig_step="sample"` holds between target samples; `"global"` updates each step. No `$past` of ghosts or `schedule_before` in ghost definitions. Use packed integrals (including multidimensional vectors) or fixed unpacked arrays of integral leaves (≤256 elements and ≤4096 total bits).

Pure `function automatic` helpers take explicit `input` arguments without defaults. Use local typedefs, bounded `for` loops, local blocking updates, `return`, complete `if/else` or `case`/`casez` with `default`. Pass packed arrays explicitly rather than indexing `let` aliases. No implicit state reads, recursion, static storage, timing, or `casex`.
