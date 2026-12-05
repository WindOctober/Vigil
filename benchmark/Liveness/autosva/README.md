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
generated section. Vigil selects 10 liveness assertions with the upstream
`ASSERT_INPUTS=0` binding. The targets model transaction IDs,
outstanding requests, eventual responses, and handshake progress.

The source SVA is useful, but the upstream open-flow result must not be treated
as an unbounded liveness baseline without modification:

- generated `.sby` files use `mode prove`, not `mode live`;
- the `live` task and `aiger suprove` engine are commented out;
- the scripts use `read -verific`, which requires the proprietary Verific
  frontend.

Vigil generates one bind and one target selection per numbered case. This is a
source-SVA benchmark layer, not yet an open unbounded-proof baseline. See
the descriptors under `../cases/` for the maintained cases.

Each case holds reset active across a rising clock edge to initialize the DUT
and its synchronous monitor. CVA6 cases also assert reset on a distinct falling
reset edge. Reset is released with the clock low and remains inactive during
verification. Other inputs are not constrained by the startup sequence.

Both FIFO cases assume downstream fairness (`out_val |-> s_eventually(out_rdy)`).
Case 351 checks eventual output of a tracked ID; case 352 checks input handshake
or withdrawal. Both use a symbolic tracking ID.
Retired cases 350, 360 and 362 selected input-contract assertions by reversing
the upstream binding; they are not upstream verification targets.

The four PTW cases use `ft_ptw/sva/ptw_prop.sv` from AutoSVA commit
`f4873cc784968cd0a6ea140d5e2b3fb186fa23d9`, including its designer assumptions
on translation, flush, and reset. The later AutoSVA2 revision disabled that
monitor and removed those assumptions.
The MMU cases retain the PTW hardware but omit this additional monitor:
its active section has no assumptions or selected MMU targets. Enabling
the PTW transaction monitor there would introduce new environment assumptions.
