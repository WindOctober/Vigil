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
original RTL with its assertion inserted into the DUT module. `vigil.toml` specifies
the design inputs, target, clock, and initialization policy. There are
no shared property templates or bind files. Upstream snapshots remain unchanged;
source and property provenance is recorded beside the assertion.

PWM cases reuse the upstream `SVSpec` verbatim. Other families express the
progress guarantees in SVA with explicit sampling clocks. Their comments
also record the upstream `SVSpec` (including `None` for I2C). These translations
must not be presented as equivalent to all upstream backend configurations:
several upstream SVA strings differ from the LTL formulas or are not valid Slang
inputs. All cases use `kind = "symbolic"` in `[initialization]` to match
the upstream Boolean model: each uninitialized storage bit may start at either
0 or 1. Explicit RTL initializers are preserved; no startup reset is imposed.

The upstream SMV model observes reset once per tick; Vigil also executes the
asynchronous RTL reset between clock samples. For BLINK and GRAY properties 2
and 3, the local premise requires reset eventually to remain inactive throughout
each sampling interval (`FG !(rst || reset_seen)`), rather than only at its
endpoint; the progress guarantee is unchanged.

Generated SMV/AIG artifacts and bundled solver binaries are not benchmark
inputs and are not retained. The source lock identifies the upstream revision
from which comparison tools can be obtained independently.
