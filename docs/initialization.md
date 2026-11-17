# Initial States

`frontend::lower_with_startup` binds a `Sequence` alongside RTL and the proof
in one Slang session. Each boundary's `assume` is a side-effect-free, one-bit
SV expression, resolved in its configured instance scope. `hold` resolves
top-level input names to signal IDs; it is invalid at the first boundary.
The returned `ResolvedSequence` retains these predicates, hold bindings, and
the unspecified-storage policy. The caller supplies them to initialization;
binding alone neither executes the protocol nor adds RTL assumptions.

`TransitionSystem::initial_state` combines source effects, an explicitly supplied
low-level protocol, and the unspecified-storage policy into one predicate `I`.
The default policy uses source initialization with language defaults. A case can
instead select arbitrary known initial values for unspecified storage:

```json
"initialization": { "kind": "symbolic" }
```

This preserves declaration initializers, supported `initial` assignments, and
source initial assumptions. Only otherwise unspecified storage receives fresh
symbolic 0/1 bits; it is neither fixed to zero nor assigned X/Z. This policy does
not change expression evaluation to two-state semantics or restrict external
inputs. `verification::task::Task` owns this configuration together with the target,
clocks, and environment. Direct certificate checks and LLM sessions use the same
task; the LLM transport neither selects nor implements initialization.

Protocol types and policies live in `initialization`. The frontend only binds
protocol expressions to VIR; the task selects their initialization policy.
Filesystem handoff is handled by `workspace`, and `reporting` serializes typed
checker outcomes without participating in acceptance decisions.

An asynchronous reset startup is selected separately:

```json
"initialization": { "kind": "reset", "signal": "rst_ni", "active_level": 0 }
```

This executes inactive-to-active-to-inactive input boundaries through the RTL
transition relation, with other inputs stable. The proof begins after release.
The input must be scalar and its event edge must agree with the configured level;
synchronous reset requires an explicit sequence instead. No register
values are assigned by configuration. Without this field (or with `kind: source`),
the presence of reset logic does not imply reset execution.

Running-phase RTL premises apply at the released proof boundary and subsequent
verification steps, not throughout the startup pulse. Source `initial` assumptions
still apply at their original execution positions. The reset prefix is an explicit
environment premise under the settled-input model, not a full time-zero scheduler.
The running clock schedule starts at the released boundary, not during the prefix;
the scheduler binds its initial phases to the resulting clock levels. Explicit
`initial_phase` values apply here; otherwise the clock contract specifies the
allowed phases compatible with the resulting level. Name-only and object clock
configurations use the same rule. Global-step liveness checking starts at this
boundary, observing properties only when their target edges occur. No finite
first-sample projection or hidden initial-phase restriction is added.

Source effects include constant declaration initializers, race-free zero-time
blocking `initial` assignments, and immediate initial assumptions at their execution
positions. Unspecified four-state storage defaults to X and two-state storage to
zero. `kind: symbolic` selects the low-level `SymbolicBits` policy; neither
policy discards explicit initialization.

## Input sequences

A case can specify consecutive settled input boundaries using SV predicates:

```json
"initialization": {
  "kind": "sequence",
  "uninitialized": "symbolic_bits",
  "steps": [
    {"assume": "clk == 0 && rst_n == 1 && seed <= 10"},
    {"assume": "clk == 0 && rst_n == 0", "hold": ["seed"]},
    {"assume": "clk == 1 && rst_n == 0", "hold": ["seed"]},
    {"assume": "clk == 0 && rst_n == 0", "hold": ["seed"]},
    {"assume": "clk == 0 && rst_n == 1", "hold": ["seed"]}
  ]
}
```

Slang resolves expressions in the unique top instance, or an explicit `scope`.
Predicates constrain inputs, not stored state or temporal history. `hold` names
top-level inputs that remain equal to the preceding boundary; boundary zero
cannot use it. Unmentioned inputs remain symbolic within the configured input
domain. Data inputs are held stable whenever event inputs change, matching the
existing race-free execution model. Use a separate preparation boundary to change
data before an event. Each step is a boundary, not an implicit clock cycle.

The ordinary RTL relation determines synchronous and asynchronous responses.
Source initialization executes first; `uninitialized` defaults to
`language_default`. No internal register is assigned by the protocol. The final
predicate retains all symbolic correlations and prefix constraints, but input
restrictions do not persist into subsequent execution. Running RTL premises apply
at the proof boundary as before. An infeasible prefix cannot establish a proof.

Sequences contain 2..257 boundaries. Multiple reset inputs can be ordered in one
sequence; this does not enable a multi-clock running scheduler. The trusted case
protocol is rebound alongside every certificate and exported as `startup.json`
in the read-only agent context. It is not an agent-editable proof premise.

Sequence history consists of fresh existential witnesses. Check initial
coverage with `I AND NOT coverage`; negating raw `I` is not a projected-set complement.

Multiple writers, cross-block races, delayed/nonblocking initialization, waits,
time-zero combinational dependencies, and mutable memories remain unsupported.
Unsupported RTL initialization is rejected, not replaced by guessed reset values.
