# Vigil: A Verilog Verifier

## Build with the Slang FFI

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
cargo test --locked --all-targets
```
