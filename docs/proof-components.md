# Proof Components

Vigil separates concrete RTL modeling, local proof-obligation checking, and temporal planning:

- `symbolic`: RTL transitions, clock schedules, initialization, and sampled histories.
- `verification::coverage`: initial and successor coverage of an abstract graph.
- `verification::rank`: known-value unsigned ranking obligations.
- `verification::region`: recurrent-region establishment and closure obligations.
- `verification::scc`: strongly connected component decomposition of the abstract graph.
- `logic`: temporal formula retention, normalization, and GF/FG acceptance planning.
- `verification::liveness`: replays a [reduced liveness contract](logical-reduction.md) against the RTL.
- `verification::composition`: replays DAG-ordered temporal lemma bundles and checks joint consequence.

## Fixed Inputs and Coverage

`Task` fixes the RTL, target assertion, clock schedule, and initialization. `Task::check_coverage()` checks only graph coverage without dispatching temporal progress rules.

```sh
cargo run --locked -- --case /path/to/vigil.toml --output-dir /path/to/context
cargo run --locked -- --case /path/to/vigil.toml \
  --verify-abstraction --certificate /path/to/graph.sva
```

Local coverage applies supported boundary and single-sample premises; multi-step temporal premises are retained in VIR for the logical layer and reported as deferred.

The first command exports read-only context without launching an agent. The second reports `abstraction_coverage` with `property_proved: false` even when coverage succeeds.

## Agent Transport

`llm::session::run` pairs agent instructions with a host-owned checker callback. Candidates are UTF-8 text in `proof/candidate.txt`, exchanged over atomic mailbox files. When a mailbox check accepts a candidate, the host saves those verified bytes to `accepted.txt`; otherwise it checks the final workspace file afresh after the agent exits.
