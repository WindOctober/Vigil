# Slang-to-VIR Lowering

The frontend uses Slang v12.0 through native CXX bindings. Both Cargo profiles
link the installed Release ABI; Debug-only or unclassified Slang installations are rejected.

| API | Result |
| --- | --- |
| `ffi::compile` | Compilation diagnostics and status. |
| `frontend::lower` | Owned VIR design and source-file table. |
| `frontend::lower_with_model` | VIR design and an [annotated SVA graph](abstraction-model.md). |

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

## Limits

VIR representability does not imply frontend support. Rejected forms include
interface/composite ports, inout/ref connections, open nested inputs,
tasks, procedural loops, writable function arguments, clocking variables/skews,
named assertion instances and
locals, nested property clocks, and unsupported types, calls, or driver controls.
Package classes and unsupported alias types are rejected, even when unused.
Elaboration-time package calls use Slang's constant evaluation; runtime calls
retain their function bodies in VIR but remain subject to the executor's function
support limits. The implicit `std` package is not exported.

`Signal.kind` is a placeholder; storage and port direction are authoritative.
Lowering does not execute processes, resolve nets, or prove IEEE equivalence or
properties. Structural regression tests are not semantic proofs.

With Slang configured, run `cargo test --locked --all-targets` and
`cargo clippy --locked --all-targets -- -D warnings`.
