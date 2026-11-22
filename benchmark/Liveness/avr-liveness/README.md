# AVR Legacy Source-RTL Liveness Suite

## Provenance

- Upstream: <https://github.com/aman-goel/avr>
- Pinned commit: `9a76dc632066c4416cebccda3a4974a4f8adede8`
- License: GPL-3.0; see `upstream/LICENSE`.

`upstream/` is a focused vendored snapshot containing only the three source
designs that publish the selected liveness properties. AVR's verifier source,
hundreds of unrelated invariant benchmarks, Git history, and pre-generated
BTOR2 translations are excluded.

## Vigil Scope

- `h_TreeArb`: 8 no-starvation properties, documented upstream as passing
  only with fairness constraints;
- `h_Vending`: 1 eventual beverage-release property, documented as passing;
- `v_Unidec`: 1 eventual-trap property, documented as failing.

The original properties are commented out and use `##[0:$]`. This delay range
is standard SVA, not deprecated syntax. Vigil calls the examples legacy
because the source omits explicit clocking/reset on the property, leaves the
fairness contract informal, and uses older procedural RTL style.

`normalized/` supplies explicit-clock `s_eventually` checker modules while
leaving upstream source untouched. The tree-arbiter checker makes the missing
environment contract explicit: a client in `locking` must eventually receive
a high `choice` input and release the resource. This is one reasonable
formalization of the upstream fairness note, not an upstream-authored
constraint.

TreeArb also names a module `cell`, which is a reserved SystemVerilog keyword.
`normalized/tree_arb_rtl.sv` renames it to `arb_cell`. The normalized TreeArb
and Unidec RTL omit the unclocked `assert property (prop)` safety checks;
neither is a liveness target or an environment assumption.

Vending uses the non-standard parameter-sized literal spelling `BITS'd0` and
`BITS'd1`. Its normalized copy uses the standard sized-cast forms `BITS'(0)`
and `BITS'(1)`; see `normalization/vending-slang-v11.patch`.

Run a frontend check for one case with:

```bash
python3 ../tools/check_case.py avr-liveness.tree-arb.client0
```
