# Validation Status

Validation was run on 2026-07-15 with the local Slang v11.0 build.

## Passing Checks

- All 166 canonical NeuralMC source SystemVerilog designs parse under IEEE
  1800-2023.
- All 15 NeuralMC source-LTL-to-SVA template modules parse under IEEE
  1800-2023 and are referenced by all 219 manifest rows.
- All 195 retained BedRock-RTL `.sv` files parse with `BR_ASSERT_ON` and
  `BR_ENABLE_FPV`; the seven retained `.svh` files resolve through includes.
  Of these, 22 files contain the retained liveness-token inventory.
- All four active AutoSVA monitor files parse. The normalized PTW monitor
  activates the upstream generated block and repairs its three zero-width
  literals.
- Both official SymbiYosys liveness sources parse, including the SystemVerilog
  embedded in `aiger_options.sby`.
- All 3 Caliptra ECC liveness property modules parse, and their 26 assertion
  instances align with the public report: 3 holds and 23 no-convergence rows.
- The exact 9-file AutoSVA-CVA6 closure fully elaborates MMU, PTW, and TLB and
  yields 7 transaction-contract rows.
- The exact 46-file OpenTitan SystemVerilog closure parses with the production
  assertion macros enabled. Nine files contain the active unbounded constructs:
  20 assertions and 1 assumption.
- All 3 AVR designs parse with their explicit-clock checkers. The two legacy
  syntax normalizations are mechanically checked against the upstream files.
- All 219 NeuralMC liveness tasks resolve to an existing source SV, source LTL,
  normalized SVA template, and experiment driver.
- All 420 numbered directories match `cases/index.csv`, select exactly one
  assertion target, resolve every `case.json` `inputs.files` entry, and contain
  no AIGER or SMV benchmark input. The checked suite split is 219 NeuralMC, 130 BedRock, 13
  AutoSVA, 2 SymbiYosys, 26 Caliptra, 20 OpenTitan, and 10 AVR cases.
- The 130 BedRock cases map one-to-one to formal design/property families.
  `bedrock-selection.csv` records the selected configuration and the size of
  its original candidate set; the complete 3711-task matrix remains cached.
- Representative numbered cases from all seven suites pass the local Slang
  v11 parse-only frontend. Licensed build closures remain represented by their
  Bazel, FuseSoC, or Caliptra compile metadata.
- The four added suites register 64 source-level rows. Their 26 distinct
  registered source/property files have no exact hash duplicate among the 381
  pre-existing Verilog/SystemVerilog benchmark files. This older table is
  a source-registration audit and includes contracts and an assumption; it is
  not the canonical solver-task count.

Run the complete check from the `Vigil` directory:

```bash
bash benchmark/Liveness/tools/validate_sources.sh
```

## Preserved Upstream Issue

AutoSVA's preserved `ft_ptw/sva/ptw_prop.sv` block-comments the generated
transaction monitor and contains three illegal zero-width literals:

```systemverilog
0'b0
```

Vigil does not modify the vendored source snapshot during validation. The generated
`autosva/normalized/ft_ptw/ptw_prop.sv` removes only those block-comment
delimiters and replaces `0'b0` with `1'b0`; `tools/build_cases.py` mechanically
checks both source locations before regenerating it. The older literal-only
patch remains under `autosva/normalization/` for provenance.

AVR TreeArb uses the reserved identifier `cell`, and AVR Vending uses
non-standard parameter-sized literals such as `BITS'd0`. Upstream remains
unchanged; the exact frontend-only normalizations are recorded under
`avr-liveness/normalization/`.

This validation covers source syntax, suite completeness, and cross-file
alignment. It does not claim that the current host can run every proof backend:
JasperGold, VC Formal, and Verific require licenses, while SBY liveness also
requires an installed SuperProve executable.
