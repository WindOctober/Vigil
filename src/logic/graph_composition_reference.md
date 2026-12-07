# Temporal composition (`candidate.txt` JSON instead of a flat graph)

Use a cut when flat induction stalls on layered progress: e.g. prove that a
sub-handshake finishes repeatedly, then use that fairness to rank a downstream
counter. For an async link, cuts must still be assertions on the goal's sampling
clock and edge. The case fixes the RTL, initialization and environment.

Write `lemmas.sva` in this workspace. Bind declarations directly in the RTL
instance (`vig_scope` from the RTL index); no ports, hardware, local variables,
assumes, preprocessor directives or `assert property` wrappers:

```systemverilog
(* vig_scope = "dut" *) module Cuts;
  (* vig_temporal_lemma *) property SubReady;
    @(posedge clk) s_eventually !sub_busy;
  endproperty
  (* vig_temporal_lemma *) property Delivered;
    @(posedge clk) s_eventually delivered;
  endproperty
endmodule
```

Submit the manifest itself in `candidate.txt`, not a path to the manifest:

```json
{
  "lemmas_file": "lemmas.sva",
  "lemmas": [
    {"target":"SubReady", "reduction":"sub.json", "proof":"sub.sva"},
    {"target":"Delivered", "using":["SubReady"], "reduction":"del.json", "proof":"del.sva"}
  ],
  "goal": {"using":["Delivered"], "reduction":"goal.json", "proof":"goal.sva"}
}
```

`using` defaults to `[]` and may name only earlier listed, proved leaves. Never
list the goal as a leaf. Existing RTL assertions need no `lemmas_file`. Use
regular files and relative paths inside this workspace (no symlinks or `..`).

Start with just `{"lemmas_file":"lemmas.sva","lemmas":[{"target":"SubReady"}]}`.
The first entry missing either file returns `describe.context` (source
conjuncts) and `describe.bindings` (exact AP meanings). Use this entry's own
APs, not the top-level reduction's numbering. Write a Stage 1 reduction JSON
and a graph SVA with `vig_target` equal to the entry's target. Keep the proved
entry and add the next one, initially without evidence. A description spends
only a bounded non-formal retry if no new formal check ran on the way there.

Unchanged proved leaves hit the cache even when you append unrelated lemma
declarations. Inspect `failed_leaf` / `failed_goal` and `next_check` on failure.
Omit `goal` to try pure temporal consequence of the listed lemmas under the
fixed environment; a counterword here is not an RTL refutation. Otherwise use
a `goal` entry to finish on RTL with the selected premises. Acceptance always
re-lowers the entire captured bundle without reusing leaf verdicts. Identical SMT
queries can reuse answers from this proof session; standalone `--check-composition`
replays without any solver cache.
