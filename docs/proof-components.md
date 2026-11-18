# Proof Components

The framework separates concrete modeling, local checking, and logical planning.
It does not infer a property proof from the shape of an RTL assertion.

- `symbolic` builds RTL, clock, initialization, and sampled-history relations.
- `verification::coverage` checks graph coverage relative to trusted setup.
- `verification::rank` constructs known-value, unsigned order obligations.
- `verification::region` constructs establishment and closure obligations.
- `verification::scc` identifies structural components, not concrete bad executions.
- `logic` retains temporal formulas, normalization, and GF/FG acceptance planning.
- `verification::liveness` checks the [reduced liveness contract](logical-reduction.md) against the RTL.

A rank comparison, graph coverage result, or logical plan alone is not an RTL
property proof. A proof rule must connect these components and justify every
auxiliary update, premise, and acceptance condition.

## Fixed Inputs and Coverage

`Task` fixes the RTL, target identity, clock settings, and initialization. Its
`check_coverage()` method checks only the candidate graph. It does not classify
the target or dispatch a temporal proof rule.

```sh
cargo run --locked -- --case /path/to/case.json --output-dir /path/to/context
cargo run --locked -- --case /path/to/case.json \
  --verify-abstraction --certificate /path/to/graph.sva
```

Temporal source premises retain their full VIR representation for the logical
layer. Local coverage applies only supported boundary and single-sample premises;
remaining premises are explicitly reported as deferred. Its transition domain is
therefore an overapproximation, not a claimed encoding of the entire contract.

The first command exports context without launching an agent. The second reports
`abstraction_coverage` with `property_proved: false`, including when coverage succeeds.

## Agent Transport

`llm::session::run` accepts instructions and a host-owned checking callback.
Candidates are opaque UTF-8 text in `proof/candidate.txt`; their syntax belongs
to the selected checker. Requests use atomic mailbox files. After the agent
stops, the host checks the final bytes again before saving `accepted.txt`.

`accepted` means only that the host-selected component check passed. The transport
does not interpret targets, add assumptions, or claim that an RTL property holds.
