# Tests

`slang_frontend_smoke.rs` checks Slang compilation, elaboration, and analysis through the
Rust FFI only.
No test currently claims symbolic execution, abstraction soundness, or proofs.
The FFI tests require a Slang installation under `$SLANG_ROOT`.

`frontend.rs` checks owned Slang-to-VIR lowering against the real LFSR design,
targeted structural fixtures, and explicit unsupported-input boundaries.
See [the lowering contract](../docs/slang-lowering.md).

`slang_build.rs` exercises Release ABI selection and Debug-only rejection using
controlled CMake package metadata. Run the suite in both Cargo profiles to check
the real installed Release library: `cargo test --locked --all-targets` and
`cargo test --release --locked --all-targets`.

`cli.rs` exercises the `vigil SOURCE.sv MODEL.vig` input contract, including
include paths, macro definitions, and input errors.

`test_benchmark_catalog.py` checks descriptor discovery, command construction,
and rejection of invalid selectors, unsafe paths, and modified source files.
Run it with `python3 -m unittest discover -s tests -p 'test_*.py'`.

All 87 historical SystemVerilog fixtures are retained as inputs for the new
backend. Their names (especially `_unsupported`) and comments may encode old
backend decisions; they are not the new verifier's support contract.
