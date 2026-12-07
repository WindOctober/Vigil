# Initial States

`frontend::lower_with_startup` binds a startup `Sequence` alongside the RTL and proof
in one Slang session. Each boundary's `assume` is a side-effect-free 1-bit SV expression
resolved in its configured instance scope; `hold` resolves top-level input names to
signal IDs (invalid on boundary 0).

`TransitionSystem::initial_state` combines source initialization, an optional startup
protocol, and the unspecified-storage policy into one initial predicate `I`. Source
effects include constant declaration initializers, race-free zero-time blocking `initial`
assignments, and immediate initial assumptions at their execution positions.

## Unspecified-Storage Policy

By default (`language_default`), unspecified four-state storage starts at `X` and
two-state storage at `0`. A case can instead assign arbitrary known 0/1 bits to
unspecified storage:

```toml
[initialization]
kind = "symbolic"
```

This preserves declaration initializers, supported `initial` assignments, and source
initial assumptions; only otherwise unspecified storage receives fresh symbolic bits.
It does not change expression evaluation to two-state semantics or restrict external
inputs.

## Asynchronous Reset Startup

An asynchronous reset pulse can be configured with:

```toml
[initialization]
kind = "reset"
signal = "rst_ni"
active_level = 0
```

This runs inactive -> active -> inactive boundaries through the RTL transition relation
with other inputs held stable, and starts verification after release. The signal must
be a scalar input whose edge agrees with `active_level`; synchronous reset requires an
explicit input sequence instead. Without this section (or with `kind = "source"`),
reset logic in the RTL is not automatically exercised.

Running-phase RTL premises apply from the released proof boundary onward, while source
`initial` assumptions still apply at their source positions. The running clock schedule
starts at the released boundary, binding initial phases to the resulting clock levels
(respecting `initial_phase` if set). Interval counters start at `initial_gap` (or any
value in `[0, max_edges]`) and do not count startup edges.

## Input Sequences

A case can specify 2..257 consecutive settled input boundaries using SV predicates:

```toml
[initialization]
kind = "sequence"
uninitialized = "symbolic_bits"

[[initialization.steps]]
assume = "clk == 0 && rst_n == 1 && seed <= 10"

[[initialization.steps]]
assume = "clk == 0 && rst_n == 0"
hold = ["seed"]

[[initialization.steps]]
assume = "clk == 1 && rst_n == 0"
hold = ["seed"]

[[initialization.steps]]
assume = "clk == 0 && rst_n == 0"
hold = ["seed"]

[[initialization.steps]]
assume = "clk == 0 && rst_n == 1"
hold = ["seed"]
```

Slang resolves expressions in the unique top instance or an explicit `scope`. Predicates
filter startup paths by settled inputs, registers, or derived signals at that boundary.
To express a posedge-sampled condition, place it on the boundary **before** the rising
edge; the next boundary already reflects that edge's register updates. `hold` keeps
named top-level inputs equal to the previous boundary (disallowed at boundary 0);
unmentioned inputs stay symbolic within the input domain. Data inputs stay stable
whenever event inputs toggle, matching the race-free step model, so use a separate
preparation boundary to change data before an event.

Source initialization runs first (`uninitialized` defaults to `language_default`), and
the ordinary RTL relation computes synchronous and asynchronous responses. Prefix
correlations persist into the released state, while startup input predicates do not
persist into running steps. An infeasible startup sequence fails initial feasibility.

Multiple reset inputs can be ordered in one sequence; multi-clock running schedules
are configured separately under `[[clock]]`. The host exports the startup sequence as
read-only `startup.json` in the agent context. Because sequence history introduces
existential witnesses, initial coverage is checked via `I AND NOT coverage` rather than
negating raw `I`.

Multiple writers, cross-block races, delayed/nonblocking initialization, waits,
time-zero combinational dependencies, and non-constant or dynamic-array initializers
are rejected.
