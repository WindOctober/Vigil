# Symbolic Transitions

`TransitionSystem::with_expressions` converts supported VIR into shared four-state
formulas. Each storage update is an expression over pre-state and step inputs;
`relation` equates post-state storage with these expressions. Inactive processes
retain their previous values. The concrete edge catalog contains one complete
transition, `T0`, including all process event guards.

Blocking assignments substitute values immediately. Nonblocking assignments
retain pre-commit reads, with the last executed assignment winning within a
process. Branches merge through nested ITEs. Procedural `if` uses definite truth;
integral `?:` uses four-state branch merging. Simultaneous events share pre-state.

Requested expressions have three frames: `pre_expressions` uses old storage and
old inputs, `expressions` uses old storage and step inputs, and `post_expressions`
uses updated storage and step inputs. Combinational dependencies are reevaluated
in each frame. Composing steps must identify each target boundary with the next
source boundary, including input history.

## Execution Boundary

This is an atomic, settled-input hardware-state projection, not a delta-cycle
simulator. `input_protocol` separately expresses data stability when event inputs
change; it is not assumed by `relation`. Clock periods, phase relationships, and
fairness require explicit environment constraints. `declaration_initial` contains
storage defaults and constant declaration initializers, not a reset guarantee.

Supported forms include packed expressions, whole-signal assignments, ordinary
`case`, and acyclic continuous / `always_comb` drivers. Unsupported forms fail
explicitly, including mutable memories, runtime function calls, partial writes,
latches, derived clocks, multiple drivers, delays, wildcard or qualified cases,
and blocking writes to module storage in clocked processes. Static assertions and
diagnostic-only initial assertions are observers, not assumptions. State-changing
assertion actions, RTL concurrent assumptions, and executable initial blocks are
rejected; simulation termination is not modeled.

Run `cargo test --locked --test symbolic_smt` for transition regressions against
the three native solver backends, including the LFSR recurrence.
