# Vigil Liveness Benchmarks

This directory preserves vendored source snapshots, not nested Git
repositories. Each `upstream/` directory contains only benchmark RTL, SVA,
property provenance, and a practical source/build closure. Tool binaries,
generated results, unrelated designs, and VCS metadata are excluded. Generated
cross-suite metadata lives in `manifests/`. The canonical solver-task view
lives in `cases/`, with one assertion target per numbered directory.

Origin URLs and exact Git commits are recorded in `sources.lock.json`; the
materialized path policy is recorded in `snapshot.lock.json`. Exact retained
files for BedRock, OpenTitan, Caliptra, and CVA6 are locked in
`source-closure.lock.json`; validation rejects any unlisted file.

## Included Suites

| Suite | Role | Source-level RTL | Property form | Public comparison path |
|---|---|---:|---|---|
| `neuralmc` | Main reproducible RTL/LTL corpus | Yes | External source-level LTL | NeuralMC and nuXmv upstream |
| `bedrock-rtl` | Main source-semantic SVA corpus | Yes | Native `s_eventually` SVA | JasperGold/VC Formal upstream; normalize for SBY |
| `autosva` | Generated transaction-liveness corpus | Yes | Native `s_eventually` SVA | JasperGold; SBY flow needs repair for liveness |
| `caliptra-ecc` | Hard ECC proof corpus | Yes | Native `s_eventually` SVA | Public commercial report: holds and no-convergence cases |
| `autosva-cva6` | MMU/PTW/TLB DUT closure | Yes | AutoSVA transaction contracts | JasperGold paper results; reuses generated AutoSVA monitors |
| `opentitan-fpv` | Production source FPV corpus | Yes | `s_eventually`, `strong(##[n:$])` | JasperGold/VC Formal drivers; full monorepo dependencies remain external |
| `avr-liveness` | Legacy source-RTL control cases | Yes | Commented `##[0:$]`, normalized to `s_eventually` | Fairness-positive, positive, and negative cases |
| `symbiyosys` | Open-tool conformance source | Yes | Native `s_eventually` SVA | SBY `mode live` + `aiger suprove` |

The canonical inventory contains **420 independent cases**:

| Suite | Numbered cases | Counting rule |
|---|---:|---|
| NeuralMC | 219 | Published RTL variant and source LTL pair |
| BedRock-RTL | 130 | One representative configuration per formal design/property family |
| AutoSVA | 13 | Active generated `s_eventually` assertion targets |
| SymbiYosys | 2 | One native and one embedded source-SVA target |
| Caliptra ECC | 26 | Published liveness assertion instances |
| OpenTitan FPV | 20 | Active assertion targets; the fairness assumption is environment only |
| AVR liveness | 10 | Normalized positive, fairness-conditional, and negative targets |

A case means one fixed design configuration and one assertion target.
Assumptions are attached to the case environment and never counted as targets.
JG and VC Formal variants of the same BedRock elaboration are comparison
backends, not duplicate cases. BedRock's complete matrix has 30 source target
labels, 2692 distinct formal configurations, and 2719 backend target entries;
their applicable label/configuration product is 3711 tasks. The canonical set
groups those tasks into 130 `(formal design family, property)` groups and keeps
one deterministic lower-medoid representative from each group. The full matrix
remains recoverable from `manifests/bedrock-formal-configs.json`.

Commented temporal strings are never counted as active targets. In particular,
BedRock has `strong(##[...:$])` examples in comments, and AutoSVA's upstream
PTW generated monitor is block-commented. The normalized source and
`cases/index.csv` are authoritative.

## Tracks

### Source LTL

NeuralMC provides plain SystemVerilog DUTs and stores the specification outside
the DUT in experiment drivers. Its Vigil manifest aligns each source design
with the source-level LTL and normalized SVA template only.

### Source SVA

BedRock-RTL, Caliptra, OpenTitan, and generated AutoSVA monitors provide direct
IEEE SystemVerilog Assertions such as:

```systemverilog
request |-> s_eventually response
```

Vendor macros are preserved in the upstream copy. A normalized Vigil property
must expand the clock, reset, assertion/assumption role, and macro body before
cross-tool comparison.

### Conformance

The SymbiYosys copy contains the maintained official examples and regression
tests that define the open SBY liveness path:

```text
mode live
aiger suprove
```

This is a conformance source, not a scale benchmark.

### Input Format Policy

Vigil's benchmark inputs must retain Verilog/SystemVerilog source semantics.
Pure AIGER/bit-blasted suites are excluded because they cannot evaluate
source-aware projection, hierarchy, types, procedural structure, or SVA
lowering. Verification tools may still generate AIG internally as a backend
representation.

The NeuralMC snapshot retains only source SystemVerilog and the source-level
LTL experiment drivers. Pre-generated SMV/AIG derivatives and bundled solver
binaries are deliberately excluded. The same source-only policy removes AVR's
pre-generated BTOR2 files.

## Semantic Normalization

The source-level formulas are expressible in standard SVA. Common mappings are:

```systemverilog
// G(req -> F rsp)
req |-> s_eventually rsp;

// GF p
always s_eventually p;

// FG a -> GF b
(s_eventually always a) implies (always s_eventually b);
```

The last form is valid IEEE SVA and parses with the local Slang v11 build, but
not every backend accepts nested temporal operators directly. For those tools,
Vigil should lower the same canonical LTL to a monitor with explicit justice
and fairness signals.

`disable iff (reset)` is not interchangeable with `FG !reset`. The former
aborts active assertion attempts whenever reset is asserted; the latter is an
environment liveness premise that reset eventually remains inactive.

## Manifests

Regenerate the source inventory and numbered cases from the `Vigil` directory:

```bash
python3 benchmark/Liveness/tools/build_inventory.py
python3 benchmark/Liveness/tools/build_cases.py
python3 benchmark/Liveness/tools/validate_cases.py
```

Run the complete Slang and integrity validation with:

```bash
bash benchmark/Liveness/tools/validate_sources.sh
```

Outputs:

- `manifests/neuralmc.csv`: source SV, source LTL, normalized SVA template, and
  experiment-driver alignment.
- `manifests/caliptra-ecc.csv`: one row per ECC liveness assertion instance.
- `manifests/opentitan-fpv.csv`: active properties, roles, source lines, and
  FuseSoC core mappings.
- `manifests/avr-liveness.csv`: legacy source and normalized checker mapping.
- `manifests/bedrock-formal-configs.json`: cached upstream Bazel target graph
  used for deterministic parameter expansion.
- `manifests/bedrock-selection.csv`: the 130 property families, candidate
  counts, and selected representative configurations.
- `cases/index.csv`: canonical ID-to-task benchmark table.
- `cases/LIV-NNNNNN/case.json`: one fixed configuration and one assert target.
- `cases/stats.json`: checked canonical totals and BedRock expansion statistics.

Upstream copies remain multi-property where that is how they were published;
case splitting belongs in the generated case layer, not in preserved sources.
See `cases/README.md` for the schema and regeneration policy.

List or parse one of the newly registered source cases with:

```bash
python3 benchmark/Liveness/tools/check_case.py --list opentitan-fpv
python3 benchmark/Liveness/tools/check_case.py LIV-000391
```

See `VALIDATION.md` for the latest checked status and known upstream syntax
issues.
