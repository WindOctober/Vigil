# Vigil

Vigil is a source-level SystemVerilog and Verilog liveness verifier. It lowers
RTL and SVA assertions through Slang into a symbolic transition system, checks
temporal reductions with nuXmv or Spot, and verifies abstraction-based liveness
proofs or counterexample lassos using a native SMT portfolio (Bitwuzla, cvc5,
and Z3).

## Build

Prerequisites (Linux x86_64): CMake 3.28+, Make, Python 3, a C++20 compiler,
Rust, `curl`, `unzip`, Meson/Ninja, `pkg-config`, and GMP/MPFR development
headers.

Create `.env` from `.env.example`, set `SLANG_ROOT`, and run:

```sh
source .env
git init tools/slang-master-src
git -C tools/slang-master-src fetch --depth 1 https://github.com/MikePopoloski/slang.git "$(cat cpp/slang_config/revision.txt)"
git -C tools/slang-master-src switch --detach FETCH_HEAD
git -C tools/slang-master-src apply "$PWD/cpp/slang_config/source-buffer-checkpoint.patch"
cmake -S tools/slang-master-src -B tools/slang-master-build -G "Unix Makefiles" \
  -DCMAKE_BUILD_TYPE=Release -DSLANG_LIB_NAME=svlang-vigil \
  -DBUILD_SHARED_LIBS=ON -DSLANG_USE_MIMALLOC=OFF -DSLANG_INCLUDE_TOOLS=OFF \
  -DSLANG_INCLUDE_TESTS=OFF -DSLANG_INCLUDE_INSTALL=ON
cmake --build tools/slang-master-build -j
cmake --install tools/slang-master-build --prefix "$SLANG_ROOT"
bash scripts/install-solvers.sh
cargo test --locked --all-targets
```

`scripts/install-solvers.sh` installs Bitwuzla 0.9.1, cvc5 1.4.2, and Z3 5.3.2
under `.envs/solvers`. For temporal checking, set `VIGIL_NUXMV_BIN` (or pass
`--nuxmv PATH`) or `VIGIL_SPOT_BIN` (or pass `--spot PATH`).

For `--prove` / `--propose-reduction`, Vigil invokes `codex` using your local
`~/.codex/config.toml` by default. To override the model or connect to a custom
OpenAI-compatible endpoint, set `VIGIL_CODEX_BASE_URL`, `VIGIL_CODEX_API_KEY`,
and `VIGIL_CODEX_MODEL` (see `.env.example` for all options).

## Quick Start

```sh
source .env

# Inspect AP bindings and exported temporal formulas for a case
cargo run --locked -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml --describe-logic

# Replay a checked reduction and proof certificate offline
cargo run --locked -- --case benchmark/Liveness/cases/LIV-000053/vigil.toml \
  --check-reduction examples/reductions/delay.json \
  --check-proof tests/fixtures/reduced/delay.sva

# Run end-to-end automated liveness search (exit 0 = proved, 3 = refuted, 2 = unresolved)
cargo run --locked --release -- --case benchmark/Hard/cases/H16_abr_keccak_round/vigil.toml \
  --nuxmv .envs/nuxmv/bin/nuXmv --prove --output-dir ../var/proofs
```

## Benchmarks

Benchmarks use a versioned `vigil.toml` manifest format under `benchmark/`:

- [`benchmark/Liveness/`](benchmark/Liveness/README.md): 310 liveness cases
  collected from NeuralMC, BedRock-RTL, AutoSVA, SymbiYosys, Caliptra ECC,
  OpenTitan FPV, AVR, and Ibex.
- [`benchmark/Hard/`](benchmark/Hard/README.md): 30 larger single-clock and
  multi-clock/CDC RTL liveness cases across BedRock-RTL, OpenTitan, Adams
  Bridge, PULP AXI / `common_cells`, CVA6, HPDcache, BlackParrot, ZipCPU, and
  `verilog-axis`.

## Documentation

- [`docs/slang-lowering.md`](docs/slang-lowering.md) — Slang-to-VIR frontend lowering and supported SystemVerilog subset.
- [`docs/symbolic-transitions.md`](docs/symbolic-transitions.md) — Symbolic transition semantics, clock schedules, races, and native SMT solving.
- [`docs/initialization.md`](docs/initialization.md) — Storage initialization policies, reset startup, and input sequences.
- [`docs/logical-reduction.md`](docs/logical-reduction.md) — Checked temporal reductions, cross-clock premises, PSL export, and lasso replay.
- [`docs/abstraction-model.md`](docs/abstraction-model.md) — `.sva` abstraction certificates, state/temporal lemmas, ranks, and ghost state.
- [`docs/coverage.md`](docs/coverage.md) — Initial and successor coverage obligations.
- [`docs/proof-components.md`](docs/proof-components.md) — Module layout, CLI modes, and agent mailbox transport.

## License

Vigil is licensed under the [GNU General Public License v3.0](LICENSE)
(`GPL-3.0-only`). Third-party RTL benchmarks under `benchmark/` retain their
original upstream licenses.
