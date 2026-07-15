# Numbered Liveness Cases

This directory is the canonical solver-task view of the source benchmark.
Each `LIV-NNNNNN/` directory selects exactly one assertion target under one
fixed design configuration. Assumptions are environment metadata and are not
numbered as targets. JasperGold and VC Formal variants of an otherwise
identical elaboration are comparison backends of one case, not separate cases.

## Layout

Each numbered directory contains:

- `case.json`: complete machine-readable case metadata, including source files,
  frontend options, assumptions, and the single selected assertion target.
- Optional generated adapters such as `bind.sv` or an extracted embedded
  `top.sv`.

`index.csv` is the master benchmark table. `id-map.json` preserves the mapping
from semantic keys to opaque numeric IDs, so later regeneration appends IDs
instead of renumbering existing cases. `stats.json` records the checked totals.
`schema.json` documents the required `case.json` shape.

## BedRock Selection

BedRock publishes parameterized Bazel formal targets. A source assertion label
is therefore not by itself a fixed solver task. Vigil first expands each label
over the upstream legal configurations and merges tool-only JG/VCF duplicates.
It then groups the matrix by `(Bazel package, generator, top, property)` and
keeps one representative from each of the 130 groups.

The `property-family-lower-medoid-v1` policy prefers omitted parameter
overrides, otherwise minimizes distance from each parameter's lower median. It
avoids structurally degenerate `Depth=1` and `Num*=1` values when a nontrivial
candidate exists, then uses lower complexity and canonical JSON as tie-breaks.
The selected Bazel target remains in `case.json` and owns the complete RTL,
bind, and assumption dependency closure. `manifests/bedrock-selection.csv`
records every selection and its original candidate count.

When mutually exclusive generate branches reuse one assertion label, Vigil
creates one logical target for that configuration and records every declaration
site in `target.source_variants`.

## Regeneration

From the `Vigil` directory:

```bash
python3 benchmark/Liveness/tools/build_inventory.py
python3 benchmark/Liveness/tools/build_cases.py
python3 benchmark/Liveness/tools/validate_cases.py
```

The committed BedRock configuration cache makes normal regeneration independent
of a local Bazel installation. Refresh it only after updating BedRock:

```bash
python3 benchmark/Liveness/tools/build_cases.py \
  --refresh-bedrock --bazel /path/to/compatible/bazel
```

Inspect or frontend-parse one case with `tools/check_case.py`.
