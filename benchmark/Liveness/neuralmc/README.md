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

`../manifests/neuralmc.csv` aligns every task with:

- its source `.sv` design;
- the source-level LTL from the experiment driver;
- the corresponding standard SVA template module in `normalized/`;
- the experiment driver that defines the published task combination.

Generated SMV/AIG artifacts and bundled solver binaries are not benchmark
inputs and are not retained. The source lock identifies the upstream revision
from which comparison tools can be obtained independently.
