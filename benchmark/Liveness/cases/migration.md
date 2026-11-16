# Imported configuration boundaries

Configurations preserve selected target labels and top-level parameter values.
Source files under `upstream/` are unchanged. A nonempty
`unsupported_requirements` prevents execution; clearing it requires implementing
the referenced contract, not merely obtaining a successful compile.

| Cases | Reference and treatment |
| --- | --- |
| 220–349 | BedRock `BUILD.bazel`, `manifests/bedrock-formal-configs.json`, and the selected formal Tcl. Cases 225–228, 242–245, 286–289 and 299–308 include translated Tcl properties and explicit clocked startup sequences; 225–228 retain the standard arbiter task's request-hold assumptions. The omitted `fifo/fpv/br_ram_invariant.tcl` data dependency has been restored and translated for the seven flop FIFO cases. Other Tcl contracts and commercial VIPs remain unresolved; no stubs are supplied. Case 224 selects a target explicitly disabled upstream. |
| 350–362 | AutoSVA `files.vc`, `FPV.tcl`, and source monitors. Bind parameters remain separate from DUT parameters. MMU includes the upstream PTW bind. FIFO 350/352 now execute clocked reset, including monitor state. Case 351 retains the previously validated language-default-startup experiment, not the upstream reset setup. |
| 363–364 | SymbiYosys `aiger_options.sby` and `fib.sby`, live tasks. Source copies add labels only, preserving procedural guards and fairness. Uninitialized storage is symbolic. Case 363 is expected to fail upstream. |
| 365–390 | Caliptra `compile.yml` and `formal/readme.md`. Available RTL/packages and constraints replace syntax-only projections. External dependencies, cutpoints, assertion/assumption role changes and startup setup remain unresolved. `TOP` is defined only for `ecc_dsa_ctrl`. |
| 391–410 | OpenTitan formal `.core` files and JasperGold `fpv.tcl`. Formal cores select their testbench and binds, not an unconstrained assertion module. Available dependencies are included; missing generated/technology primitives are not approximated. Library-only targets still need an integration harness. Arbiter cases 400/401 have source-backed reset configurations. |
| 411–420 | AVR commented legacy goals plus the existing local normalization. Strong eventuality and explicit clocks formalize intended liveness, not an equivalence claim for weak unbounded-delay syntax. TreeArb fairness is a local interpretation of an informal upstream requirement. Vending's undriven coin source is symbolic. |
| 421–423 | Local imported variants. PPC 421 is not the pinned upstream PPC implementation. LFSR 422 keeps its existing reset/environment configuration. Ibex 423 now supplies the wiring and reset-release premise documented beside its recurrence assertion. |

The normalized AutoSVA PTW transaction section was already enabled locally from
commented upstream text, with three illegal zero-width literals repaired. It is
an adapted task, not a verbatim active upstream property. No missing assertion
or assumption is silently deleted to make compilation succeed.

Configuration validity, full compilation, checker admission and proof success
are separate outcomes. In particular, a valid configuration does not imply that
VIR lowering, clock scheduling or initialization supports the design.

The translated BedRock reset checks are not disabled during reset. Input
constraints retain their original reset or sender-reset guards and sampled
`$stable` expressions; output checks remain assertions, never assumptions.
Ordinary reset sequences execute one active reset edge. Credit variants execute
a reset-stage edge and the additional first formal reset cycle required by
`assume -bound 1`; input preparation separates those cycles. Reset-stage credit
bounds, push/RAM-valid restrictions, and sampled credit stability remain explicit.
The final boundary releases reset; `ResetReleased` constrains subsequent rising
samples, representing the released phase rather than imposing reset forever.
Unreset storage remains symbolic, and startup-only input bounds are not permanent
premises. This is a settled-input encoding of the selected Tcl protocol, not a
claim to reproduce Jasper's reset-analysis implementation.

Flop FIFO cases 288–289 and 304–308 additionally preserve the original RAM
contract. At a sampled `$fell(rst)`, each RAM word is assumed zero; this restricts
the formal environment and is not an RTL reset write or a permanent zero-value
constraint. The shared SVA adapter uses the elaborated RAM geometry and retains
the selected-bit Wolper coloring check as an assertion. Its guard is `!rst` for
the ready/valid variant and `!(rst || push_sender_in_reset)` for the credit
variant. These guards do not disable the RAM-release assumption.

Cases 350/352 have no additional Tcl data constraints. Case 350 checks downstream
fairness as an assertion (`ASSERT_INPUTS=1`). Case 352 assumes fairness
(`ASSERT_INPUTS=0`) and selects the input handshake-or-drop target.
