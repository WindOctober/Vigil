# Checked logical reductions

The host binds the original SVA target and temporal premises to Boolean
propositions on one infinite sampling trace. Each AP means definite satisfaction
of its RTL expression, not four-state SV negation. The agent cannot change
these bindings, the clock, initialization, or source assumptions.

A JSON candidate supplies Boolean histories (`name`, `initial`, `update`),
a reduced `target`, and reduced `assumptions`. A history's initial value and
simultaneous update define exactly what it remembers from prior samples.
Updates may read current APs and current histories, never future values.

The reduced formulas must be Boolean combinations of GF/FG state predicates.
The checker retains the histories as fresh propositions and constructs:

```text
Delta = initial(H) & G(and_h (X h <-> update_h(AP, H)))
```

Total Boolean updates give each original AP trace exactly one history extension.
For the target and premises separately, Spot must establish UNSAT for both
`Delta & original & !reduced` and `Delta & reduced & !original`.
**Note:** This encoding uses Spot's future-LTL checker instead of requiring a
past-LTL solver. It checks the use of memory against the original contract on
every trace, not the meaning suggested by a variable name. Errors or timeouts
never certify a reduction.

Only successful checks create a `CheckedReduction`. Its monitor updates at
the bound sampling event and holds otherwise. GF/FG clauses feed subsequent
abstraction and ranking checks. `reduction_validated` is not `property_proved`;
SAT indicates a logical mismatch, not a concrete RTL counterexample.
