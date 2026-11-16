# AutoSVA Suite

## Provenance

- Upstream: <https://github.com/PrincetonUniversity/AutoSVA>
- Pinned commit: `cfeb42d827fa80282db552aac2a9ee917ad04dcd`
- License: custom Clear BSD terms restricted to academic and research use;
  see `upstream/LICENSE`.
- Paper: <https://arxiv.org/abs/2104.04003>

`upstream/` is a focused vendored snapshot containing the quickstart FIFO and
generated FIFO/MMU/PTW/TLB formal monitors. The generator implementation,
media/documentation bundle, caches, and Git history are excluded.

## Vigil Scope

The four published monitor files contain 19 lexical `s_eventually` tokens,
including assumptions, a commented TLB target, and the block-commented PTW
generated section. Vigil's active normalized view has 13 assertion targets and
5 temporal environment assumptions. The targets model transaction IDs,
outstanding requests, eventual responses, and handshake progress.

The source SVA is useful, but the upstream open-flow result must not be treated
as an unbounded liveness baseline without modification:

- generated `.sby` files use `mode prove`, not `mode live`;
- the `live` task and `aiger suprove` engine are commented out;
- the scripts use `read -verific`, which requires the proprietary Verific
  frontend.

Vigil generates one bind and one target selection per numbered case. This is a
source-SVA benchmark layer, not yet an open unbounded-proof baseline. See
the descriptors under `../cases/` for the 13 maintained cases.

`LIV-000351` uses `undriven_nets: symbolic` for AutoSVA's symbolic ID and the default
`input_domain: two_state` for external ports. The original RTL and monitor are
unchanged. This configuration retains language-default initialization, not an
assumed startup reset. Four-state inputs define a different verification problem.

Cases 350/352 use clocked reset sequences from `ft_fifo/FPV.tcl`, including the
bound monitor. Case 352 assumes downstream fairness (`ASSERT_INPUTS=0`) and
selects the input handshake-or-drop target. Case 350 instead asserts downstream
fairness (`ASSERT_INPUTS=1`); it must not be treated as an environment assumption.

The upstream PTW monitor also contains three illegal `0'b0` zero-width
literals, while its generated transaction section is enclosed in a block
comment. Vigil preserves the upstream file and mechanically generates
`normalized/ft_ptw/ptw_prop.sv` with that section active and the literals fixed.
