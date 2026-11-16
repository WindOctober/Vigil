# Symbolic Transitions

`TransitionSystem::with_expressions` converts the supported VIR subset into shared
symbolic formulas. Each event has a Boolean guard and conditional updates;
the complete relation equates post-state storage with expressions over pre-state
storage and sampled inputs. Inactive processes retain their previous storage.
`pre_expressions` use old inputs and storage; `post_expressions` use new inputs and
updated storage. `expressions` retain the execution-time view (old storage, new
inputs, with level-sensitive storage settled). Combinational dependencies are substituted independently in each frame.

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
commits their nonblocking assignments, and settles latches again. Enabled processes
share an execution snapshot; blocking writes update only the current process state.
Input history is explicit, including X/Z edge transitions.

`input_protocol` requires data inputs to remain unchanged when any clock/reset
input changes. It is separate from `relation`; the CLI does not assume this
additional restriction. Multiple event inputs may
change together. Composing steps requires equating one step's post-state and
sampled inputs with the next step's pre-state and previous inputs, respectively.
Running schedules use `ClockModel` as described below; raw startup sequences retain
the explicit input-boundary protocol.

This is a hardware-state projection, not a delta-cycle simulator. Static assertions
and diagnostic-only initial assertions are observers. Supported RTL assumptions
are extracted separately and explicitly conjoined by the proof checker; diagnostics
and simulation termination are not executed. State-changing assertion
actions are rejected. `declaration_initial` contains
storage defaults and constant declaration initializers, not a reset-reachable state.
`initial_state` composes source initialization, an optional low-level input protocol, and
boundary assumptions under an explicit unspecified-storage policy. See
[initialization](initialization.md). Initial constraints never restrict `T0` itself.

## Clock Schedule

`schedule_clocks(design, specs)` resolves explicit scalar external clock inputs.
A spec is either a signal name or a configuration containing `signal`, `period`,
`low_ticks`, optional `advance_group` / `initial_phase`, `progress`, and `inputs`.
The default waveform has period 4 and low_ticks 2; custom periods currently retain
that low_ticks default unless it is specified explicitly.

Each clock carries current/next phase and a Boolean advance. An advancing phase
increments modulo period; otherwise it holds. Phases below low_ticks are low,
and the remaining phases are high. Level changes select the original RTL events;
a phase advance need not be a clock edge. Every global step advances at least one
time base. Ungrouped clocks advance independently; clocks with the same group
share one advance while retaining their own periods and initial phases.

Data is stable at its assigned clocks' edges. Unassigned inputs are conservatively
stable at every configured edge. Other steps permit changes subject to the source
environment. Asynchronous event handling retains raw data-stability constraints
without freezing unrelated clocks. This is an explicit synchronous environment
contract, not a complete SystemVerilog event-region simulator.

A sole time base advances every step. Multiple time bases may starve individually;
`progress: true` declares infinite advancement for its group, not advancement on
every step. Without initial_phase, all legal phases matching the initial clock
level remain possible. Startup executes explicit clock/reset input boundaries
without phase scheduling; only its final boundary is connected to running phases.

The low-level caller conjoins `clock_constraints()` with the RTL relation.
Configured liveness adapters and sampled ranking are separate integration layers.

## Values and Expressions

`input_domain` defaults to `two_state`: external inputs carry arbitrary known bits.
`four_state` permits X/Z where the port type allows them; internal storage and
expression types are unchanged. Startup frames preserve the same input domain.

`undriven_nets` defaults to `ieee`, interpreting completely undriven ordinary
wire/tri/uwire nets as Z. The explicit `symbolic` mode instead supplies arbitrary
known bits per step, subject to applicable clock and environment constraints.
It does not imply temporal stability or replace actual drivers. Both settings
are trusted case configuration, not certificate assumptions, and are reported
with verification results. The CLI accepts `--input-domain` and `--undriven-nets`
for direct source input; case runs use the corresponding JSON fields.

Each N-bit value has N-bit `payload` and `special` formulas. Their per-bit encoding
is `(special, payload)`: `00 = 0`, `01 = 1`, `10 = X`, `11 = Z`. Solver guards remain
ordinary Booleans. Operators preserve unknown intermediate results even for
two-state operands; actual two-state conversions clear unknown bits.

Procedural `if` uses definite truth; integral `?:` uses four-state branch merging
(IEEE 1800-2023, 11.3.4 and 11.4.11). Nested ITEs share subexpressions. Blocking
assignments update `SymState`; NBA operands capture values when executed, while
pending writes commit afterwards with last-write priority per bit. Branch merges
preserve both pending values and guards. Expression assignments, increments, and
short-circuit effects use the same state and write machinery; order-sensitive
operand effects are rejected. Pure observations cannot modify state.

`SymState` holds values, pending writes, assigned-bit masks, and `BoolTerm`
constraints. The scheduler supplies `ExecutionContext`; initialization mode is not
part of symbolic state. `BoolTerm` wraps the shared DAG through checked constructors,
not a separate expression representation. SV truth conversion remains explicit.

Supported forms include packed values, arithmetic except exponentiation, bitwise
and logical operations, comparisons, shifts, casts, concatenation, replication,
packed selection, ordinary `case`, whole/partial procedural assignments, and acyclic
`always_comb` / continuous drivers. Constant unpacked arrays can be indexed.
Packed writes preserve untouched four-state bits. Incomplete `always_comb` and
blocking `always_latch` assignments retain old values through branch ITEs; only
outputs with incomplete assigned-bit masks retain storage. Fully assigned outputs
remain combinational expressions. Acyclic latch cones settle after input changes,
after clocked updates, and after source initialization.

`$stable`, `$changed`, `$rose`, and `$fell` keep event-indexed history. Histories
sample the source boundary, not the NBA result, and compose through startup steps.
Their initial values follow declaration/type sampling defaults, not the result of
source initialization or latch settling. `$past` and nested sampled calls remain
unsupported.

`HistoryUpdate` shares cell allocation and guarded updates across observation
consumers. Only before/after are state coordinates; sampled/value are expressions.
A cell changes at its own sampling edge and otherwise retains its previous value.
Step composition links its post-state to the next step's pre-state. Consumers supply
initial values explicitly: SVA sampling defaults are not proof-monitor defaults.

Unsupported forms fail explicitly, including mutable memories, runtime RTL function
calls, partial continuous drivers, derived clocks, overlapping writers, delays,
wildcard or qualified cases, explicit combinational read-before-write, latch
feedback, nonblocking latch assignments, and event-source-dependent latch cones.
Clocked blocking writes with cross-process reads or combinational readback are
rejected rather than assigned an arbitrary execution order.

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
