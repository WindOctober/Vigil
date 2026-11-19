# Abstraction Models

An `.sva` file contains one module wrapper with annotated `property` declarations.
The wrapper adds no hardware. Slang binds expressions in the selected RTL instance;
Vigil stores them in the design's VIR expression arena.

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

This fragment illustrates syntax, not a complete certificate.

An unsigned integral declaration annotated with `vig_observe="kind"` and
`vig_of="target"` names a read-only checker observation. It cannot initialize,
shadow, or modify RTL state. Loading preserves the alias; verification requires
its binding to checker-owned state and rejects unbound aliases.

Use `vig_observe="history"` for a checked reduction history or
`vig_observe="cancel_history"` for the stored accumulator of a host-listed
`cancelN_since` event (`vig_of` is its exact name). Both are one bit. The
accumulator starts false and records cancellations across global steps. At a
sample the event includes the current disable, then the stored bit clears.
It is neither the current reset level nor the pending state of an attempt.
Distinct names can refer to the same accumulator when the bound step event,
sample, and initialization are identical; pending obligations are not merged.
For an AP whose expression is `$stable`, `$changed`, `$rose`, or `$fell`,
`vig_observe="sampled_operand", vig_of="apN"` reads the existing previous
sample of its operand, on the AP's resolved edge. Declare it as an unsigned
four-state `logic` of the listed width so its initial X/Z bits are preserved.

A one-bit property annotated with `vig_invariant, vig_on="NodeA,NodeB"` is
conjoined with each named node predicate. It must satisfy initial and successor
coverage, not an additional assumption. The original region predicates remain
separate from these strengthened predicates.

## Attributes

| Attribute | Meaning |
| --- | --- |
| `vig_scope` | Module attribute selecting an exact RTL instance path; defaults to the sole top instance. |
| `vig_target` | Module attribute naming an existing RTL assertion in that scope. |
| `vig_clause`, `vig_cycle`, `vig_prefix`, `vig_recurrent` | Module attributes for [counterexample replay](logical-reduction.md#counterexample-replay); ordinary proof graphs omit them. |
| `vig_node` | Property name identifies a node; its body is the state predicate. |
| `vig_initial` | Node participates in initial coverage; it does not constrain RTL initialization. |
| `vig_edge` | Property body is a pre-state/input guard. |
| `vig_from`, `vig_to` | String literals naming edge endpoints. |
| `vig_transitions` | Comma-separated concrete transition IDs, such as `"T0"` or `"T0,T1"`; omitted or `"*"` selects all, `"none"` selects none. |
| `vig_require` | Property body must evaluate to constant one-bit `1` during loading. |
| `vig_rank` | Property body supplies a pure unsigned integral ranking expression, retaining its full bit width. |
| `vig_region` | Required for a rank: comma-separated node names forming one complete reachable goal-avoiding SCC. |

Each property selects exactly one active role. Role flags are bare or `= 1`;
optional flags also accept `= 0`. Names must be unique, endpoints must exist, and
at least one node must be initial. Unknown or duplicate attributes are errors.
Cycles, parallel edges, and overlapping predicates are allowed; self-loops are
never implicit.

`--show-transitions` displays the concrete transition catalog and shared update
formulas. The current implementation has one control location with one complete
atomic-step self-loop, `T0`. It includes event detection, waiting, reset handling,
and nested ITEs; it is not split by `if` branches or individual processes. IDs are
local to the elaborated design, so regenerate the catalog after changing inputs.

An abstract edge may reference the same concrete transition as other abstract
edges. References select which transitions it can cover, not which RTL transitions
are permitted to occur. Unknown IDs are rejected during verification, including on
unreachable candidate edges. Omitting the attribute preserves all-transition coverage.

## Expressions and Verification

Node and edge bodies are one-bit, side-effect-free current-state
expressions. Only `1` establishes truth; X/Z do not. Supported forms include
integral operations, selections, concatenation, replication, casts, and
`$isunknown`, `$countones`, `$onehot`, `$onehot0`, and `$clog2`.

Temporal operators, clocking, `disable iff`, sampled values, RTL function calls,
assignments, property references, arguments, and local variables are rejected in
these bodies. The wrapper accepts no ports, parameters, or imports.
RTL macros are not inherited; use elaborated parameters. Existing
[RTL lowering restrictions](slang-lowering.md) still apply.

Rank properties use the same expression grammar, but accept unsigned integral
values wider than one bit. They are unasserted certificate declarations, not
Boolean assumptions. Slang preserves the numeric operand and region metadata.
A host proof rule must choose and justify the rank obligations; declarations do
not select a rule or filter concrete transitions. See [proof components](proof-components.md).

Model-local `function automatic` declarations may supply pure helpers. Functions
take integral `input` arguments without defaults and return integral values through
`return`, complete `if/else`, or ordinary `case` with a `default`. Nested helper
calls are supported; recursion, local storage, assignments, timing, wildcard cases,
and implicit reads of RTL state are not. Pass all state dependencies as arguments.
Helpers live outside the RTL instance and cannot shadow its declarations. Their
bodies are checked even when unused or called with constant arguments.

The target retains its original SVA semantics. Assumptions and clock progress are
explicit proof premises, not established facts. RTL supplies state updates; edge
guards cannot discard concrete transitions. Loading does not prove initial or
successor coverage, nor the progress obligations needed for liveness.

See [host checking](proof-components.md) for component checks and agent transport.

## RTL Environment and Verification

Compilation inputs contain the design, assertions, and environment assumptions.
Case configuration supplies source files, top, parameters, and `targets` (a list
or `"all"`). Generated certificates are run artifacts and cannot add assumptions.

Straight-line `always_comb assume (...)` observers constrain settled boundaries.
Simple `assume property (@(posedge clk) predicate)` constrains only its sampling
event, using preponed values. Initial assumptions execute at their source position.
Other temporal premises retain their original property IDs for the logical layer;
coverage reports list them as deferred, not applied step constraints. In particular,
strong-next premises do not automatically establish target-clock progress.
Unsupported actions and mixed imperative assumption blocks are rejected.

`--verify-abstraction` checks a nonempty [initial domain](initialization.md),
initial coverage, and collective successor coverage for every node and concrete
transition. Edge guards never remove concrete behavior. A SAT witness is local
and need not be initial-state reachable. UNKNOWN cannot establish coverage.
See [proof components](proof-components.md) for SCC and ranking obligations.

```sh
cargo run --locked -- --case benchmark/Liveness/cases/LIV-000422/case.json
```

The agent writes native `candidate.sva` files and can request host-side diagnostics.
The host independently rechecks the final bytes and writes reports under
`--output-dir`. Use `--case CASE.json --certificate MODEL.sva` to recheck a
certificate against a fixed configured target without an agent. Direct frontend
inspection still accepts `SOURCE.sv MODEL.sva`; environment premises must already
be part of the compilation inputs.
