# Liveness Benchmarks

Each `cases/LIV-*/case.json` specifies a design configuration and assertion targets.
NeuralMC cases use compact execution settings and a local `design.sv` containing
both RTL and the assertion; other suites retain imported catalog descriptors.
Descriptors are maintained directly; there are no generated indexes,
separate count files, or case-generation scripts.

The collection includes NeuralMC, BedRock-RTL, AutoSVA, SymbiYosys, Caliptra ECC,
OpenTitan FPV, AVR, and Ibex. Source snapshots and required dependencies are
retained, not compiled intermediates or solver binaries.

## Inspection

Run from the Vigil repository root:

```sh
python3 benchmark/Liveness/tools/check_case.py --list
python3 benchmark/Liveness/tools/check_case.py --stats
python3 benchmark/Liveness/tools/check_case.py --validate
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --elaborate
```

The default single-case check parses source syntax. `--elaborate` compiles the
complete declared input list with the selected top and parameters. Some upstream
cases retain external build requirements and cannot elaborate independently.
Neither mode executes the RTL or proves a property. Install Slang separately
and place its executable on `PATH`, or set `SLANG_ROOT` to an installation
containing `bin/slang`. Slang is not bundled with this repository.

`LIV-000421` is a PPC arbiter implementation variant. `LIV-000422` provides the
LFSR recurrence environment and an explicit reset-startup configuration.
`LIV-000423` retains incomplete Ibex harness requirements; descriptor metadata
must not be interpreted as implemented assumptions.

## Provenance

- `sources.lock.json`: upstream revisions and individual imported-file hashes.
- `snapshot.lock.json`: retained and excluded upstream paths.
- `source-closure.lock.json`: exact file sets for focused upstream snapshots.
- `manifests/bedrock-formal-configs.json`: the upstream configuration graph,
  including configurations outside the selected cases.

Upstream scripts and formal-tool configurations remain as source provenance.
They are not required to list or validate the maintained task descriptors.
