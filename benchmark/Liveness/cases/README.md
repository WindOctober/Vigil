# Case Descriptors

Each `LIV-NNNNNN/case.json` is the authoritative description of one design
configuration and its assertion targets. The schema is defined in `schema.json`.
Optional sibling files provide property bindings or source adapters.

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

The executable subset currently requires `source_files`, a `plain` frontend with
no extra options, and no unmet harness entries or assumption metadata. Other
catalog profiles remain available to the catalog tools but are rejected by this
loader rather than approximated.
