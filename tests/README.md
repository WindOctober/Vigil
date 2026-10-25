# Tests

`slang_frontend_smoke.rs` checks direct Slang compilation and elaboration only.
No test currently claims symbolic execution, abstraction soundness, or proofs.
The frontend tests require Slang on `PATH` or under `$SLANG_ROOT/bin/slang`.

`test_benchmark_catalog.py` checks descriptor discovery, command construction,
and rejection of invalid selectors, unsafe paths, and modified source files.
Run it with `python3 -m unittest discover -s tests -p 'test_*.py'`.

All 87 historical SystemVerilog fixtures are retained as inputs for the new
backend. Their names (especially `_unsupported`) and comments may encode old
backend decisions; they are not the new verifier's support contract.
