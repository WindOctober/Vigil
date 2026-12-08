# Slang-to-VIR Lowering

The frontend lowers SystemVerilog through native CXX bindings to the [pinned Slang revision](../cpp/slang_config/revision.txt).

| API | Result |
| --- | --- |
| `ffi::compile` | Compilation diagnostics and status. |
| `frontend::lower` | Owned VIR design and source-file table. |
| `frontend::lower_with_model` | VIR design and an [annotated SVA graph](abstraction-model.md). |

## Task Snapshot Boundary

A task (or composition plan) parses its RTL once. The native snapshot retains
Slang's `Driver` alongside `syntaxTrees` because parsed trees reference its
`SourceManager` and source libraries, holding an exclusive lease across each
FFI walk. Because `Compilation::addSyntaxTree` requires a single `SourceManager`,
the [SDK patch](../cpp/slang_config/source-buffer-checkpoint.patch) checkpoints
and rolls back candidate buffer IDs, in-memory names, and directives after each
session (including on exceptions). Real file reads during elaboration (e.g., an
include inside `-G`) are sealed after host loading so candidate probes do not
grow the persistent cache, and the lease restores any parent links rewritten by
Slang's synthesized instance syntax.

Each candidate runs with fresh diagnostics, compilation, analysis, function
selection, and VIR handle mappings; syntax and binding errors return early.
Before appending proof state, Vigil verifies that the candidate's pre-model VIR
matches the host snapshot (for example, a constant `vig_require` can pull in an
RTL callee absent from the host scaffold).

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

Some constructs representable in VIR are not supported by the frontend and are
rejected explicitly: interface/composite ports, `inout`/`ref` connections, open
nested inputs, tasks, unsupported loop forms, writable function arguments,
clocking variables/skews, recursive or unsupported assertion instances and
local-variable patterns, nested property clocks, and unsupported types, calls,
or driver controls. Package classes and unsupported alias types are rejected
even when unused. Elaboration-time package calls use Slang's constant
evaluation; runtime calls keep their bodies in VIR subject to symbolic execution
limits. The implicit `std` package is not exported.

`Signal.kind` is a placeholder; storage and port direction are authoritative.
With Slang configured, run `cargo test --locked --all-targets` and
`cargo clippy --locked --all-targets -- -D warnings`.
