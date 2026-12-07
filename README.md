# Vigil: A Verilog Verifier

## Build

Vigil links a pinned Slang `master` revision through a Release CXX ABI, independently
of Cargo's debug/release profile. Debug-only Slang installations are rejected. Install
CMake 3.28+, Make, Python 3, and a C++20 compiler. Create `.env` from
`.env.example`, set the Slang installation path, then run:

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

The frontend needs the buffer-checkpoint patch above, not a stock installation
of the same Slang commit. Rebuild and reinstall the SDK when upgrading. The
separate library name keeps older executables from loading an incompatible ABI.

The solver installer targets Linux x86_64 and installs pinned native
Bitwuzla 0.9.1, cvc5 1.4.2, and Z3 5.3.2 SDKs under the ignored `.envs/solvers`.
It requires curl, unzip, Meson/Ninja, pkg-config, and GMP/MPFR development libraries.
Meson/Ninja are used only by upstream Bitwuzla; Slang continues to use Make.
Linux executables prioritize the build-time SDK paths and their bundled runtime
dependencies; no solver `LD_LIBRARY_PATH` configuration is required. Keep these
SDK installations in place, or rebuild after relocating them.
