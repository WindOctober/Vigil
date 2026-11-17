# Symbolic Transitions

`TransitionSystem::with_expressions` converts the supported VIR subset into shared
symbolic formulas. Each event has a Boolean guard and conditional updates;
the complete relation equates post-state storage with expressions over pre-state
storage and sampled inputs. Inactive processes retain their previous storage.
`pre_expressions` use old inputs and storage; `post_expressions` use new inputs and
updated storage. `expressions` retain the execution-time view (old storage, new
inputs, with level-sensitive storage settled). Combinational dependencies are
substituted independently in each frame.

`$stable`, `$changed`, `$rose`, and `$fell` use auxiliary history indexed by operand and sampling
event. History updates only on that event, including while an assertion is
disabled; comparison preserves X/Z distinctions. Its initial value is the IEEE
default sampled value: a static variable's declaration initializer or its type
default, and the type default for nets. Source `initial` execution does not replace
this default. Startup sequences compose history alongside RTL storage.

Pre/execution observations use the current pre-update sample. Post observations
describe a prospective sample at the next boundary. Nested sampled calls,
procedural sampled calls, and sampled calls inside `disable iff` remain unsupported;
the latter require mixed Observed-region evaluation. Other history operators such
as `$past` are not implemented. Distinct clock edges have independent histories,
updated only when their own events occur in the joint clock schedule.

`HistoryUpdate` shares cell allocation and guarded updates across observation
consumers. Only before/after are state coordinates; sampled/value are expressions.
A cell changes at its own sampling edge and otherwise retains its previous value.
Step composition links its post-state to the next step's pre-state. Consumers supply
initial values explicitly: SVA sampling defaults are not proof-monitor defaults.

One elaborated top may contain nested modules and bind monitors. Only top-level
input ports are free inputs; connected child ports are driven by their actuals.
`input_domain` defaults to `two_state`: top-level inputs have arbitrary 0/1 bits
at every boundary, including initialization. `four_state` permits X/Z where the
declared input type permits them; declared two-state inputs remain binary. This
environment restriction does not change RTL types, internal storage, sampled
history defaults, or undriven-net semantics. Reports record the selected domain.
Output connections preserve resolved conversions and currently require whole-signal
targets for execution. Instance registers remain distinct and update simultaneously.
Transparent input-port clock/reset aliases resolve to the top-level event source;
derived or value-changing clock connections require a scheduler and are rejected.

`transitions` is the concrete edge catalog. Each edge carries an ID, a complete
relation, post-state update expressions for all storage, and process provenance.
The current catalog contains `T0`, the full settled-input relation, even for
multiple clocks. `events` describes process scheduling within that edge, not
alternative global transitions. Simultaneous events still share pre-state storage;
no path expansion or clock-interleaving approximation is introduced.

`--show-transitions` prints the catalog and its reachable formula DAG. Definitions
are shared and topologically ordered; this diagnostic format is not SMT-LIB.

Expressions are immutable, reference-counted nodes interned with `ArcIntern`.
Cloning a term shares its node; cloning a formula preserves its input namespace.
Independent formulas have distinct inputs even when their names match. Queries
own a compact, validated DAG with query-local IDs; native solver handles remain
inside workers. Deep expression graphs are traversed and released iteratively.

## Step Contract

A step starts from a settled circuit, changes external inputs, evaluates acyclic
combinational dependencies and latches, executes enabled edge-triggered processes,
commits their nonblocking assignments, and settles latches again. Each enabled
process starts from the same execution snapshot;
blocking assignments update its own execution environment immediately.
Input history is explicit, including X/Z edge transitions.

`input_protocol` provides stable data during raw startup events. Running steps use
the clock-domain stability rules below. Composing steps links storage, inputs,
sampled histories, and every clock phase across adjacent boundaries.

## Clock Schedule

Each atomic transition is a global scheduling step. Every clock uses the same
phase update: advance modulo its period when its symbolic `advance` is true,
otherwise hold. At least one advance must be true on every global step; this
requires phase movement, not a clock edge. The clock is high when `phase >= low_ticks`; edges follow from
the old and new levels. No event-combination enumeration is needed.

Clocks have independent advances by default, even with identical periods.
Explicitly assigning the same `advance_group` shares the actual Boolean term:

```json
"clocks": [
  {"signal": "a", "advance_group": "bus", "period": 4, "low_ticks": 2, "initial_phase": 0, "inputs": ["data_a"]},
  {"signal": "b", "advance_group": "bus", "period": 6, "low_ticks": 3, "initial_phase": 1, "inputs": ["data_b"]},
  {"signal": "c"}
]
```

Here a and b advance or stall together; their periods and initial phases determine
their relative waveform. c remains independent. Periods count ticks of that
advance, not global steps or physical time. An omitted initial phase allows every
phase compatible with the startup result. Explicit phases apply after startup.

`progress: true` explicitly requires infinitely many advances. It applies to all
clocks sharing that advance, but not to unrelated clocks. With several independent
time bases, sharing alone does not imply progress or a maximum delay between samples. With a single time base, nonempty advancement
forces it to move on every step, so every member clock progresses without an
additional fairness premise. Name-only configurations use the same rule.
Direct commands accept `--clock SIGNAL` or a JSON clock object.

Inputs listed under `inputs` are held on their owners' clock edges; shared data
may have several owners. Unassigned inputs are held on every configured clock
edge. Unscheduled asynchronous events retain stable ordinary data, without
freezing other clocks. These are trusted environment restrictions, not inferred
electrical timing guarantees. Names resolve to actual input signals; derived
clocks still require additional frontend/execution support.

`undriven_nets` is a trusted case setting (`ieee` by default), also available as
`--undriven-nets` for direct source commands. Completely undriven ordinary
`wire`/`tri`/`uwire` nets are constant Z in IEEE mode. In `symbolic` mode they are
independent, arbitrary known-bit inputs at permitted input boundaries and initialization.
They follow the same domain stability rules as external ports. Stability across
successive sampling events still requires a source assumption.
Driven nets and top-level input domains are unchanged. Special net types and
partial continuous drivers remain unsupported, not silently symbolized. The
selected mode and symbolized nets appear in proof feedback and agent context.

The raw `T0` event kernel is unchanged. Verification conjoins phase/level consistency,
phase updates, nonempty advancement, and input stability. Startup sequences use raw events, then connect
to the running phase state. Reports expose the clock contract; certificates cannot
change it. This is a discrete settled-input model, not a delta-cycle simulator.

Multi-clock transitions use global steps and event-indexed sampling history, never
a fixed bound to the next sample. A group can stall while another group advances.
The recurrence checker requires target-clock progress and checks nonincrease on
intervening steps and strict descent on target events. General finite-window and
mixed-acceptance proof rules require separate adapters; they are not implemented
by the clock scheduler.

This is a hardware-state projection, not a delta-cycle simulator. Static assertions
and diagnostic-only initial assertions are observers. Supported RTL assumptions
are extracted separately and explicitly conjoined by the proof checker; diagnostics
and simulation termination are not executed. State-changing assertion
actions are rejected. `declaration_initial` contains
storage defaults and constant declaration initializers, not a reset-reachable state.
`initial_state` composes source initialization, an optional low-level input protocol, and
boundary assumptions under an explicit unspecified-storage policy. See
[initialization](initialization.md). Initial constraints never restrict `T0` itself.
The scheduler supplies an `ExecutionContext` for source initialization, combinational
evaluation, or clocked execution; `SymState` contains only symbolic execution data.

## Values and Expressions

Each N-bit value has N-bit `payload` and `special` formulas. Their per-bit encoding
is `(special, payload)`: `00 = 0`, `01 = 1`, `10 = X`, `11 = Z`. Solver guards remain
ordinary Booleans. Operators preserve unknown intermediate results even for
two-state operands; actual two-state conversions clear unknown bits.

Procedural `if` uses definite truth; integral `?:` uses four-state branch merging
(IEEE 1800-2023, 11.3.4 and 11.4.11). Nested ITEs share subexpressions. Blocking
assignments to stored signals and automatic locals update `SymState`.
NBA right-hand sides capture their value when executed; the scheduled store does
not immediately change its target, but evaluating its operands can have effects.
Branch merges retain both the pending value and whether an NBA was scheduled.
At commit, the last scheduled NBA overrides the final blocking value on its enabled
paths; otherwise the blocking value survives. Unassigned clocked paths retain storage.

Expression execution returns a value and updates `SymState`. Nested blocking
assignments and pre/post increment/decrement share the packed-write machinery;
lvalue selectors are evaluated once. Logical short circuiting guards operand
effects. An unknown integral conditional evaluates both arms; conflicting effects
with unspecified order are rejected. Ordinary case labels are evaluated in source
order, stopping at the first match. Write ownership includes effects in conditions,
initializers, and selectors. Pure observations and certificate expressions cannot
modify state. General RTL function effects still require a call-frame model.

Packed lvalues are views into whole values. Bit, part, indexed-part, packed-array
element, and nonoverlapping concatenation writes splice selected bits into the
existing value, preserving both four-state rails elsewhere. Selectors and NBA
right-hand sides are captured at execution. Unknown indices write nothing;
out-of-range selections update only their in-range overlap. Ordered pending writes
preserve last-write priority per bit. Different clocked processes may write statically
disjoint regions; potentially overlapping regions are rejected. Dynamic selections
use bounded guarded alternatives. Incomplete `always_comb` / blocking `always_latch`
assignments retain their old bits through the same branch ITEs. Only outputs with
incomplete write masks become storage; fully assigned outputs remain expressions.
Source initialization settles these latches once, without changing SVA history
defaults. Explicit reads before assignment within a combinational process remain
unsupported feedback; this is distinct from an implicit hold on a missing branch.

Supported forms include packed values, arithmetic except exponentiation, bitwise
and logical operations, comparisons, shifts, casts, concatenation, replication,
packed selection, ordinary `case`, whole and partial procedural assignments, and acyclic
`always_comb` / continuous drivers. Constant unpacked arrays can be indexed.
Unsupported forms fail explicitly, including mutable memories, runtime RTL function
calls, streaming or compound selected writes, partial continuous drivers,
derived clocks, overlapping procedural drivers, delays, wildcard
or qualified cases. Clocked blocking writes with cross-process reads or readback
through combinational drivers require event scheduling and are rejected. Settled
combinational outputs may still depend on the final updated storage.
Latch feedback cycles, nonblocking latch assignments, and latch cones depending
on edge-trigger sources remain unsupported: they require additional event-region
scheduling, not an arbitrary ordering of the existing settled-input passes.

## Native Solving

`solver::Query::new` selects Boolean assertions and observed terms from the shared
DAG. `solver::Portfolio` submits the reachable QF_BV nodes directly to the native
Bitwuzla, cvc5, and Z3 APIs through CXX. No SMT-LIB files or solver CLI are used.
SAT results include Boolean or exact-width bit-vector observations; observe both
rails to recover four-state values.

All three backends run concurrently. The first SAT/UNSAT result wins; UNKNOWN,
errors, and timeouts are nonanswers. Remaining workers are terminated and reaped.
Conflicting definite results received during the race produce an error. This is
a performance portfolio, not independent proof-certificate checking.

Workers are isolated processes of the Vigil executable, exchanging a bounded,
typed binary DAG. This permits hard cancellation even during native construction
or solving, without unsafe thread termination. `Config::worker` identifies this
executable; `Config::timeout` bounds each race after request serialization.

Add `--check-transition` to an example command to check transition consistency;
`--solver-timeout-ms` defaults to 30000. This does not prove graph coverage,
inductiveness, or liveness. `--verify-abstraction` constructs the initial and
successor-coverage obligations described in [abstraction-model.md](abstraction-model.md).
Run native regressions with `cargo test --locked --all-targets`.
