# Conditional Liveness and Certificate Refinement

The checker accepts an RTL assertion of
`@(posedge clk) [disable iff (d)] s_eventually (goal)` (also `negedge`).
`goal` is a current-state predicate. Each clock event starts an eventuality,
so the obligation is recurrence at the sampling clock, not one-time reachability.

The checker verifies initial/successor coverage first. It then finds reachable
goal-avoiding SCC candidates. Acyclicity can discharge progress; otherwise
each cyclic SCC needs a local rank property. SMT checks that its expression is
known, strictly decreases on internal target events, and never increases on other
internal steps. Both endpoints must be non-goal states in the bound region;
exits and successes need not decrease. Separate checks enforce sampling alignment,
goal retention until sampling, and inactive `disable iff`.

All proofs are conditional on the selected initial boundary, persistent premises,
continued target-clock sampling after a first event, and the atomic settled-input
transition model. Progress follows from the configured clock schedule or a source
strong-next assumption; independent clocks require explicit progress when the
schedule alone does not guarantee it. Without any sampling event, the target has
no assertion attempts. Fair-environment nonemptiness is not established. Unsupported SVA is
rejected. SAT coverage/rank witnesses and abstract SCCs are not certified infinite
RTL counterexamples; UNKNOWN or exhausted budgets never establish a proof.
The [initial-state interface](initialization.md) preserves source effects and the
selected storage policy. Initial assumptions do not become persistent premises.

## Component Boundaries

`verification` exposes coverage, inductive-region, rank-order, and transition
composition checks. These consume symbolic predicates and relations, not proof-file
attributes. `logic::normalize`, `logic::acceptance`, and `logic::tasks` retain logical
normalization and CNF/acceptance planning without prescribing a certificate syntax.
Producing a plan does not prove it: the current executable checker accepts only
the recurrence rule described above. Response, persistence, finite-window, and
joint-acceptance proof adapters are not connected. Unsupported targets are rejected.

The SVA graph loader is an adapter. Read-only observation declarations require a
trusted component binding before verification; parsing an alias does not establish
its initialization or update semantics.

## SVA Rank Properties

```systemverilog
(* vig_rank, vig_region="Waiting" *)
property Distance;
    64'(remaining) * 64'd2 + 64'(phase);
endproperty
```

This uses standard SystemVerilog attribute and SVA property syntax, parsed by
Slang. `vig_rank` is Vigil metadata: it extracts the original unsigned integral
operand, not its Boolean truth value. No `assert property` is synthesized. Pure
multi-signal expressions, arithmetic, casts, and nested conditionals are supported;
signed expressions, temporal constructs, side effects, and X/Z rank values cannot
establish a certificate. Overflow follows the expression's SV bit-vector semantics.

`vig_region="A,B"` binds an entire reachable goal-avoiding SCC, not a selected
cycle through it. Every concrete internal step is checked. Region bindings cannot
discard transitions; each SCC requires exactly one certificate. Any infinite bad
abstract path eventually remains in one SCC, where clock fairness and strict
descent contradict the well-founded unsigned order.

## Native Certificate Search

```sh
source .env
cargo run --locked -- --case benchmark/Liveness/cases/LIV-000422/case.json
```

The host fixes compilation settings, the selected RTL assertion, its source
assumptions and initialization policy. Codex reads the generated context and
creates `proof/candidate.sva` from scratch. It may edit only its proof workspace
and request diagnostics through the supplied `vigil --check-candidate` command.
The default is `gpt-6.1-sol` with medium reasoning, using the existing local
Codex provider and authentication. Overrides are documented in `.env.example`.

Candidates use the [native model syntax](abstraction-model.md), including pure
automatic helper functions. They cannot change the fixed target, instance, RTL,
or premises. Preprocessing is rejected. There is no JSON graph proposal format.

Checker requests carry exact SVA bytes through atomic files in `proof/.checks`;
no socket access or network permission is needed by the check command. The host
records snapshots and appends structured coverage/progress feedback to `checks.jsonl`.
Workspace feedback is advisory and can be modified by the agent; it is never
proof authority. The host rechecks the final candidate after the agent stops
and saves `accepted.sva` only when this independent check returns `Proven`.
The final report links to the check log rather than duplicating it. Agent output
is streamed to logs; process completion is not proof acceptance.

Run artifacts are stored under `--output-dir`. An existing certificate can be
checked without invoking an agent:

```sh
cargo run --locked -- --case benchmark/Liveness/cases/LIV-000422/case.json \
  --certificate /path/to/accepted.sva
```

The local process adapter is Linux-specific. Codex's workspace sandbox restricts
tool writes, with plugins/hooks disabled; the configured CLI and remaining local
integrations remain trusted. The host enforces request and byte budgets, a session
deadline and per-query solver timeouts. A synchronous diagnostic can extend the
session deadline; Slang parsing/elaboration has no separate process resource jail.

This is certificate search with independent checking, not a complete liveness
CEGAR algorithm. Failed rank checks do not certify infinite counterexamples.

## Design References

- [CEGAR](https://www.cs.cmu.edu/~emc/papers/Conference%20Papers/Counterexample-guided%20Abstraction%20Refinement.pdf): separate abstract counterexamples, validation, and refinement.
- [Transition Invariants](https://lics.siglog.org/archive/2004/PodelskiRybalchenko-TransitionInvariant.html): well-founded progress certificates.
- [Spot](https://spot.lre.epita.fr/ltl2tgba.html): infinite-trace acceptance, beyond finite-prefix monitoring or plain SCC reachability.
- Saria's `agent::validate_submission` and `rocq::certificate`, and [Logos](https://github.com/WindOctober/Logos): preserve the original obligation and independently check untrusted proposals.
