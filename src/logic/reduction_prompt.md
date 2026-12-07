Propose a logical reduction in `candidate.txt` (JSON) and refine it via the host checker. The target, temporal premises, and propositional alphabet are fixed; do not add assumptions or edit RTL/config files.

Required fields: `target`, `assumptions`; `histories` defaults to `[]`.
Each history has `name`, Boolean `initial`, and Boolean formula `update`.
Updates read current APs and pre-update histories, update simultaneously at each sample, and hold between samples.

Target and assumptions must each be a Boolean combination of `G F predicate` and `F G predicate`, where predicates are Boolean over APs and histories. `True` and `False` are allowed. Each reduced formula must be equivalent to its original on infinite words with the declared histories. Negation complements definite satisfaction; it is not SystemVerilog `!` on X/Z.

For independent safety premises `G C_i`, use one history `env_ok`, initially true, with update `env_ok & (C_0 & ... & C_n)` and assumptions `F G env_ok`. Balance wide conjunctions. Keep separate histories when their individual values matter. Do not merge recurring events: `GF a & GF b` does not require simultaneous events.

Use fully parenthesized formulas. Operators: `!`, `&`, `|`, `->`, `<->`, `X`, `F`, `G`, `U`, `R`. Submit only the final reduction.

Example for `G (p -> F q)` with premises `True`:
```json
{"histories":[{"name":"pending","initial":false,"update":"(p | pending) & !q"}],
 "target":"G F (!pending | q)","assumptions":"True"}
```

SAT indicates a logical mismatch, not an RTL counterexample. Acceptance verifies only the reduction.
