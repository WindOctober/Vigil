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

`undriven_nets` defaults to `"ieee"` (Z); `"symbolic"` exposes completely undriven
ordinary nets as per-step arbitrary known bits. It does not imply stability.

`input_domain` defaults to `"two_state"` (arbitrary binary top-level inputs).
Use `"input_domain": "four_state"` to permit X/Z on four-state input ports.
Internal RTL values and initialization retain their declared semantics in either
mode. Direct source commands accept `--input-domain two-state|four-state`.

Paths in this format are relative to `case.json`. Optional `parameters`, `defines`,
`include_dirs` and `initialization` supply optional execution settings. `clocks`
explicitly lists the clock inputs and is required for execution. Clock entries
may be signal names or phase schedules; `advance_group` couples related clocks.
There is no clock inference or selectable clock-model mode. Source provenance
belongs beside the assertion and in the suite source lock, not in runtime options.
All numbered cases use this configuration format.

Maintain descriptors directly. Preserve existing identifiers and assign unused
identifiers to new cases. The inspection tool discovers descriptors, checks
unique identities, and computes listings and counts without generated metadata.

Environment assumptions must be executable source inputs. Monitor parameters
remain in bind statements; `parameters` only overrides the selected top.
`unsupported_requirements`, when nonempty, prevents execution and records the
upstream setup still missing. It is not an assumption or a proof result.
See [migration notes](migration.md) for retained limitations and normalized variants.

Consumers must reject unsupported configuration features rather than ignore them.
In particular, `sequence` and `symbolic` initialization require their corresponding
startup implementations; neither may fall back to language-default initialization.

Previously generated binding files are retained as ordinary source inputs.
Source revisions and hashes are recorded in `../sources.lock.json`.

`allow_hierarchical_const: true` enables Slang's compatibility option for
hierarchical references in constant expressions. It defaults to false.

```sh
python3 benchmark/Liveness/tools/check_case.py --validate
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --show
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --elaborate
```

`targets` selects an assertion-label list or `"all"`. Selection covers elaborated concurrent assertions,
not immediate assertions; ambiguous names are rejected. Environment assumptions
belong to RTL compilation inputs, not generated abstraction certificates.
