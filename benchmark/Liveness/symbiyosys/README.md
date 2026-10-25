# SymbiYosys Liveness Conformance Source

## Provenance

- Upstream: <https://github.com/YosysHQ/sby>
- Pinned commit: `8f8833c6176be263907dea5b50da7759632aaff6`
- License: ISC; see `upstream/COPYING`.

`upstream/` is a focused vendored snapshot of the official Fibonacci liveness
example and AIGER-engine regression. The SBY implementation and unrelated
examples are obtained separately from the source-locked upstream revision.

The pinned tree contains 2 source/config files with 3 `s_eventually`
occurrences. The documented proof path is `mode live` with `aiger suprove`.
This suite is intended for parser/lowering/runner conformance rather than scale
claims. Its two targets are recorded in the corresponding `../cases/` descriptors.
