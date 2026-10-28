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

## Attributes

| Attribute | Meaning |
| --- | --- |
| `vig_scope` | Module attribute selecting an exact RTL instance path; defaults to the sole top instance. |
| `vig_target` | Module attribute naming an existing RTL assertion in that scope. |
| `vig_node` | Property name identifies a node; its body is the state predicate. |
| `vig_initial` | Node participates in initial coverage; it does not constrain RTL initialization. |
| `vig_edge` | Property body is a pre-state/input guard. |
| `vig_from`, `vig_to` | String literals naming edge endpoints. |
| `vig_transitions` | Comma-separated concrete transition IDs, such as `"T0"` or `"T0,T1"`; omitted or `"*"` selects all, `"none"` selects none. |
| `vig_rank` | Property body supplies a pure unsigned integral ranking expression, retaining its full bit width. |
| `vig_region` | Required for a rank: comma-separated names of the candidate region nodes. |
| `vig_require` | Property body must evaluate to constant one-bit `1` during loading. |

Each property selects exactly one active role. Role flags are bare or `= 1`;
optional flags also accept `= 0`. Names must be unique, endpoints must exist, and
at least one node must be initial. Unknown or duplicate attributes are errors.
Cycles, parallel edges, and overlapping predicates are allowed; self-loops are
never implicit.

An abstract edge's transition selection identifies the concrete relations it may
cover; it never removes an RTL transition. IDs are local to one elaborated design.
The current concrete catalog contains one atomic-step relation, `T0`, retaining
event detection, simultaneous updates, waiting, and branch conditions inside the
relation. It is not split by individual `if` branches or processes.

Loading checks reference syntax and rejects duplicate IDs and non-edge placement.
Existence in the concrete catalog and successor coverage require verification;
successfully loading a reference does not establish either.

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

Rank properties are unasserted numeric certificate declarations, not Boolean
assumptions. Slang retains the full integral operand, including X/Z bits; loading
does not establish that its value is known or decreasing. Region names must resolve
without duplicates. Complete goal-avoiding SCC coverage and descent are separate
liveness proof obligations. A rank cannot carry edge attributes or filter concrete
transitions.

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

See [lfsr.sva](../examples/lfsr.sva) for a runnable input example.

## RTL Environment

Environment premises come only from elaborated RTL compilation inputs. Certificates
cannot declare assumptions or clock progress. Straight-line, action-free
`always_comb assume (...)` observers provide settled-boundary constraints; simple
clocked `assume property` or `restrict property` predicates constrain only matching
events and use preponed values. Unsupported forms are rejected, not ignored.

`assume property (@(posedge clk) s_nexttime 1'b1)` requires continued sampling
after the first event; it does not require a first event. Initial assumptions are
not extracted as persistent premises. The environment predicate is separate from
the raw RTL relation; loading a contract does not prove coverage or liveness.
