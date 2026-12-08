# Liveness Benchmarks

Each `cases/LIV-*/vigil.toml` specifies a design configuration and assertion
targets using Vigil's versioned TOML manifest. NeuralMC cases include a local
`design.sv` containing both the RTL and the assertion.

The suite covers NeuralMC, BedRock-RTL, AutoSVA, SymbiYosys, Caliptra ECC,
OpenTitan FPV, AVR, and Ibex, retaining source snapshots and required
dependencies.

## Inspection

Run with Python 3.11+ from the Vigil repository root:

```sh
python3 benchmark/Liveness/tools/check_case.py --list
python3 benchmark/Liveness/tools/check_case.py --stats
python3 benchmark/Liveness/tools/check_case.py --validate
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --elaborate
```

Single-case checks parse source syntax by default; `--elaborate` compiles the
declared file list with the selected top and parameters (some upstream cases
rely on external build tooling and cannot elaborate standalone). Place `slang`
on `PATH` or set `SLANG_ROOT`.

## Provenance

- `sources.lock.json`: upstream revisions and imported-file hashes.
- `snapshot.lock.json`: retained and excluded upstream paths.
- `source-closure.lock.json`: exact file sets for focused upstream snapshots.
- `manifests/bedrock-formal-configs.json`: upstream BedRock configuration graph.
