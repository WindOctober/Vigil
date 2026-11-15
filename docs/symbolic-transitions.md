# Symbolic Transitions

`TransitionSystem::with_expressions` converts the supported VIR subset into shared
symbolic formulas. Each event has a Boolean guard and conditional updates;
the complete relation equates post-state storage with expressions over pre-state
storage and sampled inputs. Inactive processes retain their previous storage.
`pre_expressions` use old inputs and storage; `post_expressions` use new inputs and
updated storage. `expressions` retain the execution-time view (old storage, new
inputs). Combinational dependencies are substituted independently in each frame.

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
combinational dependencies, executes enabled edge-triggered processes, and commits
their nonblocking assignments. All enabled processes read the same pre-state.
Input history is explicit, including X/Z edge transitions.

`input_protocol` requires data inputs to remain unchanged when any clock/reset
input changes. It is separate from `relation`; the CLI does not assume this
additional restriction. Multiple event inputs may
change together. Composing steps requires equating one step's post-state and
sampled inputs with the next step's pre-state and previous inputs, respectively.
Clock periods, phase relationships, and fairness require additional constraints.

This is a hardware-state projection, not a delta-cycle simulator. Static assertions
and diagnostic-only initial assertions are observers. Supported RTL assumptions
are extracted separately and explicitly conjoined by the proof checker; diagnostics
and simulation termination are not executed. State-changing assertion
actions are rejected. `declaration_initial` contains
storage defaults and constant declaration initializers, not a reset-reachable state.
`initial_state` composes source initialization, an optional low-level input protocol, and
boundary assumptions under an explicit unspecified-storage policy. See
[initialization](initialization.md). Initial constraints never restrict `T0` itself.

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
automatic-local assignments update the execution environment; NBA right-hand sides
read pre-commit values, and the last executed assignment wins within a process.

Supported forms include packed values, arithmetic except exponentiation, bitwise
and logical operations, comparisons, shifts, casts, concatenation, replication,
packed selection, ordinary `case`, whole-signal assignments, and acyclic
`always_comb` / continuous drivers. Constant unpacked arrays can be indexed.
Unsupported forms fail explicitly, including mutable memories, runtime RTL function
calls, partial writes, latches, derived clocks, multiple drivers, delays, wildcard
or qualified cases, and blocking writes to module storage in clocked processes.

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
