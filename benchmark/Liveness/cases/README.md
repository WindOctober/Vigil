# Case Descriptors

Each `LIV-NNNNNN/case.json` specifies compilation inputs and assertion targets.
The schema is defined in `schema.json`. NeuralMC cases keep RTL and the target
assertion together in a local `design.sv`, with an execution-only configuration:

```json
{
  "suite": "neuralmc",
  "top": "PWM_TOP",
  "files": ["design.sv"],
  "targets": ["liveness_a"],
  "clocks": ["clk"]
}
```

Paths in this format are relative to `case.json`. Optional `parameters`, `defines`,
`include_dirs` and `initialization` supply optional execution settings. `clocks`
explicitly lists the clock inputs and is required for execution. Single-clock
verification uses an alternating 0/1 schedule; multi-clock scheduling is not yet
supported. There is no clock inference or selectable clock-model mode. Source provenance
belongs beside the assertion and in the suite source lock, not in runtime options.
Other imported suites retain the older catalog descriptors until migrated.

Maintain descriptors directly. Preserve existing identifiers and assign unused
identifiers to new cases. The inspection tool discovers descriptors, checks
unique identities, and computes listings and counts without generated metadata.

`assumptions` identifies source assumptions. `build.required_harness` records
missing environment settings; these are not active assumptions or proof results.
Published baseline outcomes remain separate from local frontend checks.

`frontend.top_parameters` specifies top-level overrides when
`configuration.parameters` describes a bound monitor instead. Syntax checks may
use `frontend.files`; full elaboration always uses `inputs.files`.

Previously generated binding files are retained as ordinary source inputs.
Source revisions and hashes are recorded in `../sources.lock.json`.

```sh
python3 benchmark/Liveness/tools/check_case.py --validate
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --show
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --elaborate
```

The Rust case loader accepts an optional `targets` assertion-label list or `"all"`,
falling back to `target.label`. Selection covers elaborated concurrent assertions,
not immediate assertions; ambiguous names are rejected. Environment assumptions
belong to RTL compilation inputs, not generated abstraction certificates.

For older descriptors, the executable subset requires `source_files`, a `plain` frontend with
no extra options, and no unmet harness entries or assumption metadata. Other
catalog profiles remain available to the catalog tools but are rejected by this
loader rather than approximated. Unmigrated catalog entries must also supply
explicit `clocks` before execution; the catalog does not guess them.
