# Slang-to-VIR lowering

`frontend::lower(&CompileRequest)` elaborates SystemVerilog and returns an owned
`LoweredDesign`. The adapter targets Slang **v12.0**. It is a structural lowering,
not a simulator, symbolic executor, or proof of IEEE conformance.

The native bridge uses the installed Slang package's Release artifact and
transitive compile/link requirements in both Cargo profiles. A Debug-only or
unclassified installation is rejected. Parsing, elaboration, and Slang analysis
must all succeed before conversion; diagnostics from all phases are captured.
Compile-request strings containing embedded NUL bytes are rejected before argv
construction.

## Ownership and layout

- `cpp/slang_session.*` owns Slang's driver, source buffers, compilation, and
  analysis results, including the semantic leading clocks of assertions.
  Category-specific, checked handles identify AST nodes during conversion.
- `src/ffi.rs` defines the private CXX transport records. No AST pointers escape
  to Rust, and no JSON or external Slang process is involved.
- `src/frontend/` separates declaration binding, type and constant conversion,
  expressions, statements, and temporal expressions. Declarations are bound
  before bodies, so references use resolved symbol identities rather than names.
- `LoweredDesign` owns the VIR and its source-file table after the C++ session is
  destroyed. `SourceSpan.file` indexes that table.

The existing `ffi::compile` API remains compilation-only. The CLI uses `lower`,
so successful parsing alone does not imply successful VIR conversion. The `.vig`
input is still checked only for its path and extension.

## Semantic mapping

The implementation was checked against these files in the Slang v12.0 source
tree, rather than against serialized AST examples:

| Slang source | Mapping constraint |
| --- | --- |
| `ast/symbols/{InstanceSymbols,BlockSymbols,VariableSymbols,SubroutineSymbols}.h` | Elaborated instance and selected generate scopes; separate net/variable storage, function formals, return variables, local lifetimes, and declaration initializers. |
| `source/ast/expressions/AssignmentExpressions.cpp` | Slang rewrites compound RHS expressions using `LValueReferenceExpression`. Only equal-type direct forms are collapsed into VIR compound assignments; promoted/result-converted forms are rejected. The operator must not be applied twice. |
| `ast/expressions/{ConversionExpression,OperatorExpressions}.h` | Preserve resolved types and implicit conversions. Streaming retains operand order, direction, slice width, and selectors; Slang's zero slice size denotes `>>`. |
| `numeric/SVInt.h` | Use `exactlyEqual` to distinguish X/Z; ordinary `logic_t` equality is four-state equality. Unknown value bits and unused padding are canonicalized to zero. |
| `ast/statements/MiscStatements.h`, `ast/expressions/AssertionExpr.h` | Preserve action blocks, property operators, ranges, repetition, explicit clock wrappers, and `disable iff`. |

Header paths above are relative to `include/slang/`. Constants and compile-time
dimension queries are evaluated by Slang; the adapter does not reimplement
constant arithmetic. Fixed unpacked array constants retain declaration order
and declared bounds. Expression result types retain width and signedness.

Net declaration assignments become continuous drivers. Variable declaration
initializers remain on storage declarations, not synthetic `initial` processes.
Named static assertions belong to their enclosing design scope; their action
expressions retain their lexical scope. Function calls are not inlined.

Clocked sampling functions inherit the property clock in a property body and
Slang's analyzed semantic leading clock in an assertion action, unless an
explicit clock argument overrides it. Clock flow does not enter disable
conditions or clock expressions: calls there must specify their own clock.
`$sampled` requires no clock and is allowed in procedural and action contexts.
These inference rules do not change value sampling: ordinary action expressions
and disable conditions retain current-value reads, while `$sampled` remains an
explicit sampled-value operation. VIR stores only `SamplingClock::Resolved`;
unresolved clocks are rejected, and source-level clock provenance is not retained.
A temporal node's category records its sequence/property use context, including
sequence expressions used as properties. Diagnostic calls retain their
arguments and lexical scope; `$time` retains its lexical time-unit exponent.

## Rejection boundary

An unsupported active node aborts conversion; no partial design is returned.
Uninstantiated generate bodies are not part of the elaborated design.

Deliberately rejected forms include nested module connections, packages and
compilation-unit declarations, tasks, writable function actuals, procedural
loops, unsupported system calls and types, explicit driver strengths, delays,
default clocking/disable declarations, procedural concurrent assertions other
than explicitly clocked `expect`, named assertion instances/local variables,
and nested clock changes within a property. Broader VIR expressiveness does
not imply that every corresponding Slang node is already lowered.

`Signal.kind` remains an analysis-role placeholder; storage and module-port
direction are authoritative. No state inference or net resolution is performed.

## Regression checks

Run `cargo test --locked --test frontend` with the configured Slang installation.
The tests lower the real `prim_lfsr.sv` at `LfsrDw=8` and `LfsrDw=32`, with
`FORMAL_LFSR_RETURN` and the original auxiliary assertions enabled. They inspect
function bodies, compound assignments, continuous drivers, reset events, and
sampled temporal structure. A separate fixture checks X/Z values across word
boundaries, signed ranges, LUT order, streaming, and action blocks. Rejection
tests distinguish successful Slang elaboration from unsupported lowering.

These are structural regressions, not an exhaustive equivalence proof or an
endorsement of every parameter configuration of `prim_lfsr`.
