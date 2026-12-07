# Slang-to-VIR Lowering

The frontend uses the [pinned Slang revision](../cpp/slang_config/revision.txt) through native CXX bindings. Both Cargo profiles
link the installed Release ABI; Debug-only or unclassified Slang installations are rejected.

| API | Result |
| --- | --- |
| `ffi::compile` | Compilation diagnostics and status. |
| `frontend::lower` | Owned VIR design and source-file table. |
| `frontend::lower_with_model` | VIR design and an [annotated SVA graph](abstraction-model.md). |

## Task snapshot boundary

A task (or one composition plan) parses its RTL once. The native handle pins
Slang's **Driver**, not just `syntaxTrees`: trees refer to its `SourceManager`
and source libraries. A session holds an exclusive lease until the last FFI
walk finishes. `Compilation::addSyntaxTree` requires the same source manager
throughout. Binding detached syntax against an unrelated manager would alias
buffer IDs; retaining every `fromFileInMemory` buffer would leak candidates.
The [SDK patch](../cpp/slang_config/source-buffer-checkpoint.patch) rolls back
new buffer IDs, in-memory names and directives after the session, including on
exceptions. Real file reads during elaboration (e.g. an include inside `-G`)
are pinned separately during host loading, then sealed: candidate-only files
and failed include probes never grow the persistent cache. Slang's synthesized instance syntax can reparent parsed
children; the lease also restores their original tagged parent links.

Each candidate gets fresh diagnostics, compilation, analysis, function
selection and VIR handle mappings. Syntax and binding failures return before
the full diagnostic/analysis pass. For valid candidates, compare the whole
pre-model VIR against the host snapshot **before** appending proof state; only
an equal design may share the snapshot. In particular a constant `vig_require`
can select an RTL callee absent from the host scaffold. Syntax-tree identity
alone is not evidence that the two VIR projections are equal.

## Conversion Contract

- Parsing, elaboration, and Slang analysis must succeed before RTL conversion.
  Unsupported active constructs fail without publishing a partial design.
- The C++ session owns source buffers and AST objects. Checked handles cross the
  FFI boundary; Rust results retain no borrowed AST pointers.
- Model expressions bind to RTL symbols before compilation diagnostics are
  collected and share the same VIR types and expression arena.
- Lowering preserves resolved widths, signedness, X/Z values, array bounds,
  conversions, and supported statement/SVA structure. Declaration initialization
  remains distinct from continuous driving and procedural execution.
- An untagged hard packed union shares one integral value across all member
  views. Reads and writes use the selected member's type (IEEE 1800-2023,
  7.3.1); soft, tagged, and unpacked unions are not modeled.
- Sampling clocks are resolved explicitly. Clock flow does not enter disable
  conditions or clock expressions; unresolved clocks are rejected.
- Empty default clocking blocks and inherited default disable conditions are
  expanded into explicit assertion controls; explicit disable clauses take precedence.
- Nested modules and bind monitors retain instance-local storage. Resolved input
  and output connections become directional continuous drivers, preserving Slang's
  conversions; named, positional, wildcard, and hierarchical references share this path.
- Packages retain a shared scope, value/type parameters, resolved type aliases,
  functions, and static storage. Qualified references, imports, and re-exports
  use Slang's resolved declaration identities; importing instances never copy
  package storage (IEEE 1800-2023, 26.2–26.3).
- Function lowering follows calls from the selected instance hierarchies,
  including bound assertions and transitive callees. Static initialization is
  retained even without a call. Slang still diagnoses the full compilation.
- Procedural `for` retains the bound initializers, condition, steps and body.
  The trip count is not an elaboration requirement.
- Same-edge procedural concurrent directives retain their statement position.
  Reaching the statement starts an attempt; subsequent changes to the guard do
  not cancel it. Cross-clock queuing and per-attempt value capture are not modeled.
- When checking a named target, an `initial` process containing only unselected
  read-only checks and diagnostic actions may be omitted, including its delays.
  Delays in startup logic that writes state or constrains inputs are not erased.

## Limits

VIR representability does not imply frontend support. Rejected forms include
interface/composite ports, `inout`/`ref` connections, open nested inputs,
tasks, unsupported loop forms, writable function arguments, clocking variables/skews,
recursive or unsupported assertion instances/local-variable patterns, nested property
clocks, and unsupported types, calls, or driver controls. Package classes and
unsupported alias types are rejected even when unused. Elaboration-time package
calls use Slang's constant evaluation; runtime calls retain their function bodies
in VIR subject to the symbolic executor's function limits. The implicit `std`
package is not exported.

`Signal.kind` is a placeholder; storage and port direction are authoritative.
With Slang configured, run `cargo test --locked --all-targets` and
`cargo clippy --locked --all-targets -- -D warnings`.
