# Case manifests

Each `LIV-NNNNNN/vigil.toml` is a versioned TOML manifest. The case ID is the
parent directory name for `vigil.toml`, or the file stem for a standalone
manifest such as `cdc_fifo.vigil.toml`. Unknown fields and versions are rejected.

```toml
version = 1
suite = "neuralmc"

[design]
top = "PWM_TOP"
files = ["design.sv"]

[verify]
targets = ["liveness_a"]

[[clock]]
signal = "clk"

[initialization]
kind = "symbolic"
```

`suite` is optional catalog metadata, not a premise. `[design]` requires a top
and an ordered, nonempty source list. Files and optional `include_dirs` resolve
relative to the manifest. `defines` supplies macros; `[design.parameters]`
accepts integer or string top-level parameter overrides. `allow_hierarchical_const`
defaults to false. `input_domain` defaults to `"two_state"`; `"four_state"`
permits X/Z on four-state inputs. `undriven_nets` defaults to `"ieee"` (Z);
`"symbolic"` exposes completely undriven ordinary nets as per-step known bits.

`verify.targets` selects `"all"` concurrent assertions or a nonempty list of
distinct labels. Ambiguous names are rejected. At least one `[[clock]]` is
required. `inputs` and `change_phase` specify data stability; `rate_inputs`
specifies synchronous input updates at `rate_edges` (default `"posedge"`).
`[clock.interval]` optionally bounds reference edges between child edges.
`[initialization]` defaults to `kind = "source"`; `"symbolic"`, `"reset"`, and
`"sequence"` select explicit startup policies (see `docs/initialization.md`).

Assumptions must be executable source inputs. A nonempty top-level
`unsupported_requirements` list prevents execution; it cannot add assumptions.
Maintain manifests directly, preserve existing IDs, and use unused IDs for new
cases. Source revisions and hashes are recorded in `../sources.lock.json`.

```sh
python3 benchmark/Liveness/tools/check_case.py --validate
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --show
python3 benchmark/Liveness/tools/check_case.py LIV-000421 --elaborate
```
