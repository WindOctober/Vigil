# Vigil: A Verilog Verifier

## Build

Vigil links a Release build of Slang v12.0 through a CXX bridge, independently
of Cargo's debug/release profile. Debug-only Slang installations are rejected. Install
CMake 3.28+, Make, Python 3, and a C++20 compiler. Create `.env` from
`.env.example`, set the Slang installation path, then run:

```sh
source .env
git clone --branch v12.0 --depth 1 https://github.com/MikePopoloski/slang.git tools/slang-src
cmake -S tools/slang-src -B tools/slang-build -G "Unix Makefiles" \
  -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_SHARED_LIBS=ON -DSLANG_INCLUDE_TOOLS=OFF \
  -DSLANG_INCLUDE_TESTS=OFF -DSLANG_INCLUDE_INSTALL=ON
cmake --build tools/slang-build -j
cmake --install tools/slang-build --prefix "$SLANG_ROOT"
bash scripts/install-solvers.sh
cargo test --locked --all-targets
```

The solver installer targets Linux x86_64 and installs pinned native
Bitwuzla 0.9.1, cvc5 1.4.2, and Z3 5.3.2 SDKs under the ignored `.envs/solvers`.
It requires curl, unzip, Meson/Ninja, pkg-config, and GMP/MPFR development libraries.
Meson/Ninja are used only by upstream Bitwuzla; Slang continues to use Make.
Linux executables prioritize the build-time SDK paths and their bundled runtime
dependencies; no solver `LD_LIBRARY_PATH` configuration is required. Keep these
SDK installations in place, or rebuild after relocating them.
