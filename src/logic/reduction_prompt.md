Propose a logical reduction, not an RTL proof. Write a JSON certificate to
candidate.txt and use the host checker to refine it. The original target,
temporal premises, AP bindings and sampling clock are fixed by the host.
Do not add environment assumptions or change RTL/configuration files.

If the context lists cancellations, their APs are fixed host observations.
`disabled_ap` suppresses a new attempt at this sample; `interrupted_ap` cancels
older attempts and includes pulses between samples. A prior pulse must not
cancel a new request. Preserve the supplied formulas; do not assume reset never
occurs. Past histories still update as declared, without an implicit reset.

Required fields: `histories`, `target`, `assumptions`.
Each history has exactly `name`, Boolean `initial`, and a Boolean formula `update`.
Updates read current APs and the history values before the update, never future values.
All histories update simultaneously at each sample and hold between samples.
Use an empty list if the reduction needs no memory.

Target and assumptions must each be a Boolean combination of `G F predicate`
and `F G predicate`, where predicates are Boolean over AP and histories.
`True` and `False` are allowed. Both reductions must be EQUIVALENT to their
fixed original formulas; strengthening premises is forbidden. Negation denotes
Boolean complement of definite satisfaction, not SystemVerilog `!` on X/Z.

Use fully parenthesized formulas. Operators: `!`, `&`, `|`, `->`, `<->`,
`X`, `F`, `G`, `U`, `R`.
The checker constrains every history's initial value and simultaneous update,
then uses Spot to check equivalence as pure-future LTL. Supply only the final
reduced formulas; do not supply intermediate equivalence steps.

Example for `G (p -> F q)` with premises `True`:

```json
{
  "histories": [{"name":"pending", "initial":false,
    "update":"(p | pending) & !q"}],
  "target":"G F (!pending | q)",
  "assumptions":"True"
}
```

SAT means a logical mismatch exists, not a concrete RTL counterexample. An accepted certificate means only that the reduction is valid;
the extended design still needs abstraction coverage and progress proofs.
