# Symbolic Transitions

`TransitionSystem::with_expressions` converts the supported VIR subset into shared
symbolic formulas (`ArcIntern`-interned immutable DAGs, traversed and dropped
iteratively). Each event has a Boolean guard and conditional updates; the complete
relation equates post-state storage with expressions over pre-state storage and
sampled inputs (plus guarded post-state references for ordered blocking races).
Inactive processes retain their previous storage.

- `pre_expressions`: old inputs and pre-state storage.
- `post_expressions`: new inputs and updated storage.
- `expressions`: execution-time view (old storage, new inputs, level-sensitive storage
  settled).

Combinational dependencies are substituted independently in each frame. `transitions`
holds the concrete edge catalog (`T0`, the full settled-input relation); `--show-transitions`
prints `T0` and its shared formula DAG.

## Sampled Histories

`$stable`, `$changed`, `$rose`, `$fell`, and `$past(expr, N, gate)` (depth 1–8; only a
definitely true gate advances history) use auxiliary `HistoryUpdate` cells indexed by
operand, edge, gate, and default. A cell updates only on its own sampling event
(including while an assertion is disabled) and holds otherwise; comparisons preserve
X/Z distinctions.

- Initial value is the IEEE default sampled value (declaration initializer or type
  default for static variables; type default for nets), unaffected by `initial` blocks.
- Pre/execution observations read the pre-update sample; nested histories sample the
  inner cell's pre-update value even when both gates fire together.
- `$past`, `$stable`, and `$changed` support fixed unpacked arrays and unpacked records;
  `$rose` and `$fell` require packed operands. Array comparisons ignore unused SMT keys
  and reject enumerations exceeding 1024 leaves.
- Procedural sampled calls and sampled calls inside `disable iff` are unsupported.

## Hierarchy, Input Domains, Event Triggers, and Races

One elaborated top may contain nested modules and bind monitors. Only top-level inputs
are free; connected child ports are driven by their actuals, and output connections
currently require whole-signal targets.

- **Input domain**: `input_domain` defaults to `two_state` (arbitrary 0/1 bits at every
  boundary including startup). `four_state` permits X/Z on four-state input ports while
  keeping declared two-state ports binary.
- **Event triggers**: RTL edge controls compare settled scalar values under old vs. new
  inputs before clocked writes. For acyclic storage-dependent triggers, NBA rounds
  compare previous and current settled edge values with inputs held fixed (bounded by
  the longest trigger chain; latch, NBA-decoder, and `@*` outputs cannot drive these
  triggers, and SVA sampling clocks must still be input ports).
- **Combinational `always @*`**: Wakes on a four-state change to any Slang-reported
  sensitive signal after inputs settle or clocked writes commit, and holds otherwise.
  Acyclic `@*` chains settle in dependency order; feedback and intra-phase glitches are
  not modeled.
- **Asynchronous `disable iff`**: Pending attempts observe the condition after each
  relevant NBA (in source order within one process, and under one shared symbolic
  interleaving across independent processes per step). Only the final settled level
  disables a new attempt.
- **Clocked blocking races**:
  - A clocked process with up to 8 whole blocking writes to one word may race with up
    to 32 straight-line NBA captures per reader (or, for a single write, one continuous
    decode depending solely on that word) via step-local interleaving cuts.
  - Other supported blocking races use a **process-atomic, settled-cone** model: each
    connected cluster gets per-step order keys so a reader sees a foreign writer's
    post-state word iff that writer precedes it. Multiple writers of the same racing
    word, NBA commits to it, repeated writes along a path, combinational read-after-write
    within the writer, and delta-cycle event propagation remain unsupported.

## Step Contract

A discrete settled-input step changes external inputs, settles acyclic combinational
logic and latches, executes enabled edge-triggered processes from the same snapshot,
commits NBAs, and settles latches again. A total `always_comb` case decoder with one
whole-word NBA per arm (including `default`) publishes its decode after Active readers
sample the previous settled value.

- Procedural `for` loops execute in the current process/function frame with a shared
  4096-iteration budget; conditions must evaluate to a definite branch at each step
  while body data may stay symbolic.
- RTL functions take input arguments and require a total return tree. Static locals
  have one slot per elaborated declaration (initialized at startup and shared across
  ordered clocked/initial calls; overwritten temporaries need no slot). Stateful calls
  in combinational drivers/observations, hierarchical local access, writable formals,
  and recursion are unsupported.
- Startup initialization and boundary assumptions are composed by `initial_state`
  without restricting `T0` itself (see [initialization.md](initialization.md)). Static
  assertions and diagnostic-only `initial` assertions are observers; state-changing
  assertion actions are rejected.

## Clock Schedule

Each configured clock independently advances or holds a 2-bit phase (`0,1` low, `2,3`
high; `1->2` rises, `3->0` falls). Every global step advances at least one clock. An
omitted `initial_phase` allows any phase compatible with the startup boundary.

```toml
[[clock]]
signal = "a"

[[clock]]
signal = "b"
[clock.interval]
reference = "a"
min_edges = 3
max_edges = 3

[[clock]]
signal = "c"
[clock.interval]
reference = "a"
min_edges = 1
max_edges = 10
```

Each child clock counts reference edges since its last counted child edge (including a
coincident reference edge); the count never exceeds `max_edges` and resets to `0` on a
counted child edge once `>= min_edges`. `reference_edges` and `child_edges` each select
`both_edges` (default) or `posedge`; `initial_gap` defaults to `[0, max_edges]`.

References must form a forest. A single connected component progresses automatically;
with multiple components, `progress = true` on any member adds a rising-edge fairness
condition for that component (with no global-step bound between independent components).
Direct commands accept `--clock SIGNAL` or a JSON clock object.

- **`inputs` & `change_phase`**: Owned inputs hold on their owners' clock edges
  (unassigned inputs hold on every clock edge). Optional `change_phase = p` restricts
  changes to advances from non-toggle phase `p` across all owners.
- **`rate_inputs`**: Model external flip-flops driven on one clock's `rate_edges`
  (`posedge` default or `both_edges`): they hold on non-driving steps, expose pre-edge
  values during Active execution and preponed sampling, and publish post-edge values at
  commit alongside DUT registers. Must be distinct from clocks, `inputs`, and async
  event inputs, and cannot feed derived triggers.
- **Async event inputs**: Unscheduled async events hold ordinary data stable without
  freezing other clocks.
- **`undriven_nets`** (`ieee` default, or `symbolic`; CLI `--undriven-nets`): In `ieee`
  mode, completely undriven ordinary `wire`/`tri`/`uwire` nets are constant `Z`; in
  `symbolic` mode, they act as arbitrary known-bit inputs following normal domain
  stability rules (partially driven nets are rejected in `symbolic` mode).

## Values and Expressions

Each N-bit value has N-bit `payload` and `special` formulas with per-bit encoding
`(special, payload)`: `00 = 0`, `01 = 1`, `10 = X`, `11 = Z`. Operators preserve X/Z
intermediates; explicit two-state conversions clear unknown bits.

- Procedural `if` tests definite truth; integral `?:` merges four-state branches
  (IEEE 1800-2023, 11.3.4 and 11.4.11). Blocking assignments update `SymState`
  immediately; NBA RHSs capture values at execution and override final blocking values
  on enabled paths at commit.
- Nested blocking writes, `++/--`, compound assignments, short-circuiting logical ops,
  `case`/`casez` (including `unique case` with side-effect-free labels), and integral
  `inside` / `case inside` (with `$` endpoints) are supported. Conflicting side effects
  with unspecified order under unknown conditions are rejected.
- Packed lvalues (bit, part, indexed-part, packed-array element, and nonoverlapping
  concatenation writes) splice bits while preserving untouched four-state rails;
  unknown indices write nothing, and out-of-range slices update only in-range bits.
  Disjoint-slice writers across continuous, combinational, and clocked processes are
  allowed; overlapping write regions are rejected.
- Incomplete `always_comb` / blocking `always_latch` assignments hold prior bits as
  latches (settled once during startup); explicit read-before-write feedback, latch
  feedback cycles, nonblocking latch writes, and latches feeding edge triggers are
  rejected.
- Fixed unpacked arrays map to SMT arrays keyed by concatenated declaration-order
  dimension offsets; invalid addresses read the language default and write nothing.
  Unpacked record leaves preserve packed field layouts (field declaration initializers
  are not modeled).
- Unsupported forms fail explicitly: exponentiation, dynamic arrays, streaming writes,
  dynamic continuous targets, cyclic derived event sources, overlapping procedural
  drivers, delays, `casex`, `unique0`/`priority` case qualifiers, and blocking races
  outside the models above.

## Native Solving

`solver::Query::new` extracts reachable BV/array assertions and observed terms into a
compact DAG with query-local IDs. `solver::Portfolio` solves queries directly through
native Bitwuzla, cvc5, and Z3 C++ APIs (no SMT-LIB CLI). Array queries use `QF_ABV`
(or `ABV` with a round-local binder, enabling `arrays-exp` on cvc5 for constant arrays).

- **Slicing**: Queries eliminate unused update equations (COI projection) while
  preserving satisfiability and requested observations. Finite reachability slices
  frames backwards from required boundary values without weakening full-state lasso
  closure or projecting across quantifiers.
- **Portfolio & Worker Pool**: Backends run in isolated worker processes of the Vigil
  binary over a typed binary protocol, using persistent pooled workers on Unix. The
  lead backend receives a brief head-start before launching secondary backends; the
  first definite `SAT`/`UNSAT` wins, remaining workers are cancelled/reaped, and
  conflicting definite results error. Each worker enforces a configurable RSS cap
  (`VIGIL_SOLVER_MAX_RSS_MB`, default 4096 MB) and recycles idle workers above the
  recycle threshold.

Use `--check-transition` to check transition consistency (`--solver-timeout-ms`
defaults to 30000), `--verify-abstraction` for graph coverage
([abstraction-model.md](abstraction-model.md)), and `cargo test --locked --all-targets`
for regressions.
