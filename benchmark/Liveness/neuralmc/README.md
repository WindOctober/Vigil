# NeuralMC Suite

## Provenance

- Upstream: <https://github.com/aiverification/neuralmc>
- Pinned commit: `f2bd71cbc2976a00897c22301f3aafbfa77a0658`
- License: BSD-3-Clause; see `upstream/LICENSE`.
- Paper: <https://arxiv.org/abs/2410.23790>

`upstream/` is a focused vendored snapshot containing the 166 source RTL
designs and the NeurIPS 2025 liveness experiment drivers. Repository history,
NeurIPS 2024 material, generated derivatives, and bundled tools are excluded.

## Vigil Scope

The current combined corpus has 166 source SystemVerilog designs and 219
liveness tasks across 11 design families. The DUT files do not embed SVA. Their
properties are external LTL strings in the experiment drivers and generated
SMV files.

Each case under `../cases/LIV-*/` contains a self-contained `design.sv`: the
original RTL with its assertion inserted into the DUT module. `case.json` holds
only the suite, top, local input files, and selected assertion labels. There are
no shared property templates or bind files. Upstream snapshots remain unchanged;
source and property provenance is recorded beside the assertion.

PWM cases reuse the upstream `SVSpec` verbatim. Other families retain the previous
LTL-to-SVA translations, now inline with explicit sampling clocks. Their comments
also record the upstream `SVSpec` (including `None` for I2C). These translations
must not be presented as equivalent to all upstream backend configurations:
several upstream SVA strings differ from the LTL formulas or are not valid Slang
inputs. No reset or initializer is added to the RTL. The twelve PWM cases and
the DELAY cases LIV-000052 and LIV-000053
explicitly select `"initialization": { "kind": "symbolic" }` for arbitrary known
initial storage, rather than simulation-default X values. Explicit source
initialization remains authoritative. Case clocks specify the running schedule.

Generated SMV/AIG artifacts and bundled solver binaries are not benchmark
inputs and are not retained. The source lock identifies the upstream revision
from which comparison tools can be obtained independently.
