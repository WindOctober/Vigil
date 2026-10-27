#!/usr/bin/env bash
# Pinned upstream stable releases, checked on 2026-10-27.
set -euo pipefail
[[ "$(uname -sm)" == "Linux x86_64" ]] || { printf 'This installer targets Linux x86_64.\n' >&2; exit 1; }
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)/.envs/solvers"
mkdir -p "$root/downloads"
fetch() {
    local name="$1" url="$2" digest="$3"
    if [[ ! -f "$root/downloads/$name" ]]; then
        curl --fail --location --retry 3 "$url" --output "$root/downloads/$name.part"
        mv "$root/downloads/$name.part" "$root/downloads/$name"
    fi
    printf '%s  %s\n' "$digest" "$root/downloads/$name" | sha256sum --check --status
}
fetch bitwuzla-0.9.1-src.tar.gz \
    https://codeload.github.com/bitwuzla/bitwuzla/tar.gz/refs/tags/0.9.1 \
    42707f38900a20bb18108e426ba667560d1fd2ccce0d4f75aa60439b546488b4
fetch cvc5-1.4.2.zip \
    https://github.com/cvc5/cvc5/releases/download/cvc5-1.4.2/cvc5-Linux-x86_64-shared.zip \
    83e3b1e7208e19f8efbf76a0a5ed6ea4ec728265d8a2e8d94553c36e93a84bc3
# The wheel contains native headers and libz3, with a compatible glibc baseline.
# No Python runtime or Python binding is used by Vigil.
fetch z3-5.3.2.whl \
    https://github.com/Z3Prover/z3/releases/download/z3-5.3.2/z3_solver-5.3.2.0-py3-none-manylinux_2_27_x86_64.whl \
    f17df07300228a383470d4b4e1ad9daf429dc94885996712a1844a8242803935
for archive in cvc5-1.4.2.zip z3-5.3.2.whl; do
    destination="$root/${archive%.*}"
    if [[ ! -d "$destination" ]]; then
        temporary="$(mktemp -d "$root/unpack.XXXXXX")"
        unzip -q "$root/downloads/$archive" -d "$temporary"
        mv "$temporary" "$destination"
    fi
done
# Build against the host libc: the official static SDK requires a newer glibc.
if [[ ! -f "$root/bitwuzla-0.9.1/meson.build" ]]; then
    tar -xzf "$root/downloads/bitwuzla-0.9.1-src.tar.gz" -C "$root"
fi
(
    cd "$root/bitwuzla-0.9.1"
    export CC="${SOLVER_CC:-/usr/bin/gcc}" CXX="${SOLVER_CXX:-/usr/bin/g++}"
    if [[ ! -f build-native/build.ninja ]]; then
        meson setup build-native --prefix="$root/bitwuzla-0.9.1/install" \
            --libdir=lib -Dbuildtype=release -Ddefault_library=shared \
            -Dtesting=disabled -Dunit_testing=disabled -Dpython=false -Ddocs=false \
            --force-fallback-for=cadical,symfpu
    else
        meson configure build-native -Ddefault_library=shared
    fi
    meson compile -C build-native -j "${SOLVER_BUILD_JOBS:-8}"
    meson install -C build-native
)
printf 'Solver SDKs installed in %s\n' "$root"
