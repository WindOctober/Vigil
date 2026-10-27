# Slang-to-VIR Lowering

The frontend uses Slang v12.0 through native CXX bindings. Both Cargo profiles
link the installed Release ABI; Debug-only or unclassified packages are rejected.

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

## Limits

VIR representability does not imply frontend support. Rejected forms include
nested module instances, packages, tasks, procedural loops, writable function
arguments, default clocking/disable declarations, named assertion instances and
locals, nested property clocks, and unsupported types, calls, or driver controls.

`Signal.kind` is a placeholder; storage and port direction are authoritative.
Lowering does not execute processes, resolve nets, or prove IEEE equivalence or
properties. Structural regression tests are not semantic proofs.

With Slang configured, run `cargo test --locked --all-targets` and
`cargo clippy --locked --all-targets -- -D warnings`.
