# Initial States

`frontend::lower_with_startup` binds a `Sequence` alongside RTL and the proof
in one Slang session. Each boundary's `assume` is a side-effect-free, one-bit
SV expression, resolved in its configured instance scope. `hold` resolves
top-level input names to signal IDs; it is invalid at the first boundary.
The returned `ResolvedSequence` retains these predicates, hold bindings, and
the unspecified-storage policy. The caller supplies them to initialization;
binding alone neither executes the protocol nor adds RTL assumptions.

Initialization policies live in `initialization`, independently of case-file
parsing and LLM transport. `verification::task::Task` fixes the target and policy
for both direct checks and agent sessions. `workspace` writes their context and
reads certificate bytes; `reporting` serializes typed checker results.

`TransitionSystem::initial_state` combines source effects, an explicitly supplied
low-level protocol, and the unspecified-storage policy into one predicate `I`.
The default policy uses source initialization with language defaults. A case can
explicitly select an asynchronous reset startup:

```json
"initialization": { "kind": "reset", "signal": "rst_ni", "active_level": 0 }
```

This executes inactive-to-active-to-inactive input boundaries through the RTL
transition relation, with other inputs stable. The proof begins after release.
The input must be scalar and its event edge must agree with the configured level;
synchronous reset requires an explicit low-level sequence instead. No register
values are assigned by configuration. Without this field (or with `kind: source`),
the presence of reset logic does not imply reset execution.

Running-phase RTL premises apply at the released proof boundary and subsequent
verification steps, not throughout the startup pulse. Source `initial` assumptions
still apply at their original execution positions. The reset prefix is an explicit
environment premise under the settled-input model, not a full time-zero scheduler.

Source effects include constant declaration initializers, race-free zero-time
blocking `initial` assignments, and immediate initial assumptions at their execution
positions. Unspecified four-state storage defaults to X and two-state storage to
zero. The low-level `SymbolicBits` option instead leaves unspecified storage as
arbitrary known bits; neither policy discards explicit initialization.

The low-level API also accepts explicit finite input sequences. Startup settings
are not certificate fields. Sequence history consists of fresh existential witnesses. Check initial
coverage with `I AND NOT coverage`; negating raw `I` is not a projected-set complement.

Multiple writers, cross-block races, delayed/nonblocking initialization, waits,
time-zero combinational dependencies, and mutable memories remain unsupported.
Unsupported RTL initialization is rejected, not replaced by guessed reset values.
