# BedRock-RTL Suite

## Provenance

- Upstream: <https://github.com/xlsynth/bedrock-rtl>
- Pinned commit: `90f02d50c056f48ad4b51928b30609cacb5fbdca`
- License: Apache-2.0; see `upstream/LICENSE`.

`upstream/` is the exact union of the 130 selected Bazel dependency graphs:
195 `.sv` files, 7 included `.svh` files, selected `BUILD.bazel` and formal Tcl
metadata, plus license/provenance files. Unselected RTL families, simulation,
generated reports, media, repository tooling, and maintenance metadata are
excluded. `../source-closure.lock.json` is authoritative.

## Vigil Scope

The retained-closure audit finds 22 files and 52 `s_eventually` tokens. After
comments and assertion/assumption roles are resolved, 19 files contain 32
active liveness assertion declarations representing 30 logical source labels;
two labels are reused in mutually exclusive generate branches. The six
`strong(##[...:$])` strings reported by the retained lexical audit are
vendor-VIP notes inside comments, not active properties.

Vigil expands the 30 labels over their applicable upstream Bazel formal target
configurations. Tool-identical JG/VCF elaborations are merged, producing a full
matrix of 3711 tasks. The canonical benchmark groups that matrix by formal
design/property family and selects one moderate, non-degenerate configuration
from each group, yielding 130 numbered cases. They cover arbitration,
FIFO/flow control, credit protocols, CSR paths, AXI isolation, and CDC FIFO
progress without weighting results by parameter-grid size.

The properties are standard SVA after macro expansion. The upstream formal test
matrix uses Cadence JasperGold (`jg`) and Synopsys VC Formal (`vcf`). Public
Slang parses the complete retained source union. Some individual commercial
elaborations additionally obtain `axi4_master`, `axi4_slave`, and
`jasper_scoreboard_3` from vendor formal libraries; Vigil does not add unsound
stubs for them. An open Vigil baseline
therefore needs to normalize each target and assumption, lower it to `$live` /
`$fair` or AIGER justice, and run SBY/SuperProve or nuXmv.

See `../manifests/bedrock-formal-configs.json` for the upstream configuration
graph. Selected configurations and their selection metadata are recorded
directly in the corresponding `../cases/LIV-*/case.json` descriptors.
