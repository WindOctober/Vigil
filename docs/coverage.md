# Abstraction Coverage

`verification::verify_coverage` checks a graph against a concrete transition
system and its configured initial relation over pre-state symbols. Use the paired
design and graph from one lowering result, and build the system with
`graph.state_expressions()`.

The checker requires a nonempty initial domain, initial-node coverage, and
collective successor coverage for every node and concrete transition. Source
environment constraints apply at their designated boundaries and sampling events.

For node A and transition T, the violation query is:

```text
A(s) AND T(s,s') AND environment(s,s')
AND NOT OR_edges[guard(s) AND destination(s')]
```

Only edges selecting T participate in the union. Edge guards never filter the
concrete premise. Missing edges and self-loops remain proof obligations.
Overlapping and empty nodes are allowed. An empty step domain satisfies successor
coverage vacuously; no separate feasibility query is needed for each node. The
initial domain must still be nonempty.

Coverage succeeds when initial feasibility is SAT and all violation queries are
UNSAT; UNKNOWN or worker errors are inconclusive. SAT witnesses preserve
four-state pre/post values for the failing local step (and may be unreachable
from initial states).
