# Abstraction Models

An `.sva` certificate contains one module wrapper with annotated `property` declarations.
The wrapper adds no hardware; Slang binds its expressions in the selected RTL instance
(`vig_scope`) and Vigil stores them in the design's VIR expression arena.

```systemverilog
(* vig_scope = "controller" *)
module ControllerAbstraction;
    (* vig_node, vig_initial *)
    property Idle; count == 0; endproperty

    (* vig_node *)
    property Busy; count != 0; endproperty

    (* vig_edge, vig_from = "Idle", vig_to = "Busy" *)
    property Start; enable; endproperty
endmodule
```

## Read-Only Observations

An unsigned integral declaration annotated with `vig_observe="kind", vig_of="target"`
reads checker-owned state without modifying RTL state. Unbound aliases are rejected.

- `schedule_before` (`bit`, `vig_of="A:B"`): true when process `A` precedes `B` in the
  current step's process-atomic schedule (even if one is disabled). `A` and `B` must be
  distinct labels in the same racing cluster from `obligation.txt` or `--show-transitions`.
  Allowed only in `vig_edge` guards (not state predicates or `$past`).
- `history` (1 bit): checked reduction history from `proof-task.json`.
- `cancel_history` (1 bit): accumulator for a host-listed `cancelN_since` event. Starts
  at 0, latches pulses across global steps, and clears after a sample includes any
  current disable. Distinct names share an accumulator only when step event, sample, and
  initialization match.
- `sampled_operand` (unsigned 4-state `logic`): previous sampled operand of a `$stable`,
  `$changed`, `$rose`, or `$fell` AP (using the exact `vig_of` name and width from
  `graph_histories` in `source-bindings.json`; unpacked operands cannot be bound).
- `clock_phase` (2-bit unsigned) and `clock_gap` (unsigned matching the child clock's
  interval width): pre/post views of scheduler state for multi-clock proofs.
- `local_var`: frozen property-local variable matching the type in `local_vars`.

Record fields (e.g. `entries[i].tag`) and hierarchical paths through generate-loop
indices and unnamed generate blocks (e.g. `gen_ports[0].genblk1.sub.q`) can be read
directly in proof wrappers and temporal lemmas.

## Invariants, State Lemmas, and Temporal Composition

- `vig_invariant, vig_on="NodeA,NodeB"` conjoins a 1-bit property with each named node
  at both boundaries; initial and successor coverage check the strengthened predicates.
- `vig_lemma` declares a global 1-bit inductive state fact, checked at startup and
  across every concrete transition before coverage and progress run. `vig_using="A,B"`
  on a lemma names strictly earlier lemmas (default: none). `vig_rule="implication"`
  checks pure algebraic entailment from `vig_using` on each boundary without a
  transition premise.
- Only after all `vig_lemma` checks return `UNSAT` may coverage and progress use proved
  lemmas. Module-level `vig_using` sets the default list for coverage and progress; an
  individual `vig_node`, `vig_edge`, or `vig_rank` can override it (`vig_using=""`
  selects none).
- Keep node predicates, lemmas, and module-level `vig_using` within the target's control
  cone, attaching heavier lemmas only to the obligations that need them.

Temporal lemmas are replayed separately via
`vigil --case vigil.toml --logic-target Goal --check-composition bundle.json`
(paths relative to the bundle):

```json
{
  "lemmas_file": "lemmas.sva",
  "lemmas": [
    {"target": "SubFinishes", "reduction": "sub.json", "proof": "sub.sva"},
    {"target": "PhaseDone", "using": ["SubFinishes"], "reduction": "phase.json", "proof": "phase.sva"}
  ],
  "goal": {"using": ["SubFinishes", "PhaseDone"], "reduction": "goal.json", "proof": "goal.sva"}
}
```

- `lemmas_file` (optional): declares read-only `(* vig_temporal_lemma *)` properties
  inside `(* vig_scope = "..." *)` wrappers (no hardware, variables, or `assume`s).
  Existing RTL assertions may be used directly as `target` without `lemmas_file`.
- `using` (optional per lemma and on `goal`): acyclic cut rule naming strictly earlier
  proved lemmas in the bundle on the same sampling clock.
- `goal` (optional): when present, proves `Goal` on the RTL using `goal.using`; when
  omitted, asks the configured temporal checker (nuXmv or Spot) whether the proved
  lemmas imply `Goal` under the original environment (only `UNSAT` proves `Goal`).

For standalone leaf development before assembling `bundle.json`, `--lemmas LEMMAS.sva`,
`--lemma-target NAME`, and repeatable `--assume-lemma NAME` test a single leaf without
ever reporting `property_proved: true`. Witness routes cannot declare lemmas.

## Attributes

| Attribute | Meaning |
| --- | --- |
| `vig_scope` | Module attribute selecting an exact RTL instance path; defaults to the sole top instance. |
| `vig_target` | Module attribute naming an existing RTL assertion in that scope. |
| `vig_clause`, `vig_cycle`, `vig_prefix`, `vig_prefix_trace`, `vig_cycle_trace`, `vig_recurrent` | Module attributes for [counterexample replay](logical-reduction.md#counterexample-replay). |
| `vig_ghost` | Declares deterministic proof-only storage. |
| `vig_step` | On `vig_ghost`: `"sample"` (default) or `"global"`. |
| `vig_ghost_init`, `vig_on="name"` | Initial value of the named ghost. |
| `vig_ghost_next`, `vig_on="name"` | Synchronous update of the named ghost. |
| `vig_lemma` | Global 1-bit inductive state fact replayed before coverage and progress. |
| `vig_using` | Comma-separated lemma names on `vig_lemma` (earlier only), `module` (default), or `vig_node` / `vig_edge` / `vig_rank` (override; `""` selects none). |
| `vig_rule="implication"` | On `vig_lemma`: proves algebraic entailment from `vig_using` without a transition premise. |
| `vig_node` | Property name identifies a node; body is the state predicate. |
| `vig_precheck="control_first"` | On a node: tries the control predicate and relevant RTL updates before checking incoming edges or unfolding a nonempty witness prefix (`UNSAT` prunes; `SAT`/`Unknown` fall through). |
| `vig_precheck_support, vig_on="Node"` | Optional follow-up precheck stages pulling extra RTL updates by dependency (never asserted). |
| `vig_initial` | Node participates in initial coverage (does not constrain RTL initialization). |
| `vig_edge` | Property body is a pre-state/input guard. |
| `vig_from`, `vig_to` | String literals naming edge endpoints. |
| `vig_transitions` | Comma-separated transition IDs (e.g. `"T0"`); omitted or `"*"` selects all, `"none"` selects none. |
| `vig_require` | Property body must evaluate to constant 1-bit `1` at load time. |
| `vig_rank` | Pure unsigned integral ranking expression (retaining full bit width). |
| `vig_rank_part, vig_on="RankName"` | Appends a lower-significance unsigned integral component to the named rank in declaration order (accepts explicitly clocked `$past`). |
| `vig_activation, vig_on="RankName"` | Optional 1-bit sampled strict-descent predicate (one per rank). |
| `vig_region` | Required for a rank: comma-separated nodes covering the SCC (including any residual SCC in an activation check). |

On the proof module, `vig_smt_seconds=10` sets the per-query native solver budget
(5–45 s, default 10), and `vig_precheck_seconds=5` (5–15 s) overrides it on a hinted
node; a tighter host limit wins. These limits exclude formula construction and do not
change the temporal checker's budget. Set `vig_inspect_smt` on the module during agent
search, or pass `--smt-dir DIR` on CLI proof replay, to dump replayable `.smt2` files.

Each property has one active role (bare or `= 1`; optional flags also accept `= 0`),
unique names, valid endpoints, and at least one initial node. Cycles, parallel edges,
and overlapping predicates are allowed; self-loops are never implicit.

`--show-transitions` prints the concrete transition catalog (`T0`, the complete
atomic-step relation) and shared update formulas. Edge guards and `vig_transitions`
partition which transitions an abstract edge covers; they never remove concrete RTL
transitions.

## Expressions and Verification

Node, edge, invariant, lemma, and activation bodies are 1-bit, side-effect-free
current-state expressions where only definite `1` holds. Supported operations include
integral arithmetic/logic, selections, concatenation, replication, casts, `$isunknown`,
`$countones`, `$onehot`, `$onehot0`, and `$clog2`.

For read-only history, a proof can declare a gated sample such as
`let last_data = $past(data, 1, hit, @(posedge clk));` (explicit clock, RTL operand
and gate, depth 1–8; nested `$past` allowed). At a matching edge this reads the
previous matching sample and updates for the next boundary; before enough hits, the
operand's default sampled value applies.

Other temporal operators, property-level clocking, `disable iff`, RTL function calls,
assignments, property references, arguments, local variables, ports, parameters,
imports, and preprocessor directives (`` `define ``) are disallowed in certificates;
pass packed arrays to `function automatic` helpers instead of indexing `let` aliases.
[RTL lowering restrictions](slang-lowering.md) still apply.

Rank properties use the same grammar with unsigned integral values wider than 1 bit
(cast signed results such as `$countones(...)` with `int unsigned'(...)` or `N'(...)`).
Multi-part ranks compare lexicographically from the primary `vig_rank` through each
`vig_rank_part`; every component must be known on both boundaries of each admitted step.

- **Direct descent / `WELL`**: Without an activation, a rank must be non-increasing on
  every admitted step of its SCC. Strict descent on a required `GF` event discharges
  the SCC directly; otherwise the `WELL` rule restricts to equal-rank steps and
  recursively discharges every surviving cyclic sub-SCC.
- **Activation**: An optional `vig_activation` requires strict descent at sampled
  activated steps and non-increase otherwise. The checker then restricts to suffixes
  with no sampled activation and discharges every remaining cyclic SCC (retaining all
  fairness events and ancestor restrictions; an activation cannot justify itself).

### Auxiliary Ghost State and Pure Helpers

`vig_ghost` adds deterministic proof-only state with one `vig_ghost_init` and one
`vig_ghost_next` (`vig_on="name"`). Init reads RTL and earlier ghosts in declaration
order; next reads all pre-state ghosts simultaneously. `vig_step="sample"` (default)
updates on the target sample and holds otherwise; `vig_step="global"` updates on every
global step. Ghosts may be packed integrals or fixed unpacked arrays of integral leaves
(≤256 elements, ≤4096 total bits); packed multi-dimensional vectors keep queries in
`QF_BV`. Witness routes also track ghosts across prefix and cycle boundaries. Do not
use `$past` of a ghost or `schedule_before` in ghost definitions.

```systemverilog
(* vig_ghost *) logic [N-1:0][W-1:0] g_owner;
function automatic logic [N-1:0][W-1:0] owners_after(
    input logic [N-1:0][W-1:0] cur, input logic en,
    input int unsigned idx, input logic [W-1:0] who);
    logic [N-1:0][W-1:0] nxt;
    nxt = cur;
    if (en) nxt[idx] = who;
    return nxt;
endfunction
(* vig_ghost_init, vig_on="g_owner" *) property OwnerInit; '0; endproperty
(* vig_ghost_next, vig_on="g_owner" *) property OwnerNext;
    owners_after(g_owner, alloc, slot, owner);
endproperty
```

Pure `function automatic` helpers take explicit `input` arguments without defaults,
return the same bounded types as ghosts (with optional local `typedef`), and allow
`return`, complete `if/else`, `case`/`casez` with `default`, bounded `for` loops, and
local blocking updates. Recursion, static storage, timing, `casex`, and implicit reads
of RTL/observations/ghosts are disallowed. Helpers are checked even when unused.

## RTL Environment and CLI

`vigil.toml` configures source files, top module, and parameters under `[design]`, and
target assertion names (or `"all"`) under `verify.targets`.

- Straight-line `always_comb assume (...)` constrains settled boundaries.
- Simple `assume property (@(posedge clk) predicate)` constrains its sampling event
  using preponed values.
- Initial assumptions execute at their source positions.
- Other temporal premises are retained for the logical layer (reported as deferred in
  standalone coverage). Unsupported actions and mixed imperative assumption blocks are
  rejected.

`--verify-abstraction` checks a nonempty [initial domain](initialization.md), initial
coverage, and collective successor coverage (a `SAT` witness is local and need not be
initial-state reachable; `UNKNOWN` is inconclusive). See
[proof components](proof-components.md) for standalone checks and agent transport.

```sh
cargo run --locked -- --case vigil.toml
cargo run --locked -- --case vigil.toml --verify-abstraction --certificate MODEL.sva
```

Direct frontend inspection also accepts `SOURCE.sv MODEL.sva` (with `--clock` for
coverage).
