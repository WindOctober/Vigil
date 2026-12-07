# Witness and Precheck Reference

## Control-First Precheck

- **`vig_precheck="control_first"`** on a `vig_node` (optional `vig_precheck_seconds=5`, range `5..15`): tries the control predicate and relevant RTL updates before checking incoming edges or unfolding a nonempty witness prefix. Only `UNSAT` prunes; `SAT`/`Unknown` fall through cleanly.
- **`vig_precheck_support, vig_on="Node"`**: optional subsequent stages whose integral expressions pull additional RTL storage updates by dependency (never asserted).

## Witness Routes (Concrete Refutation)

When a fair violating execution appears reachable, submit a witness route in `candidate.txt` (no coverage, ranks, or `vig_lemma` allowed):

```systemverilog
(* vig_scope="h", vig_target="Goal", vig_clause="clause-001",
   vig_prefix="P0,P1; P2,P3", vig_cycle="LowHold,Rise,HighHold,Fall" *)
module Witness; ... endmodule
```

- **Step limits**: At most **8192** total edges (`vig_prefix + vig_cycle`), and at most **128** explicit global steps per segment query (for a `checkpointed_lasso` without `vig_recurrent`, the last prefix segment and `vig_cycle` share one query, so their combined length must be `≤ 128`).
- **`vig_clause`**: Clause name from `../../proof-task.json` (`clause-001`, ...).
- **`vig_cycle`**: Comma-separated edges for one repeating global-step round. Because one clock period is 4 global phases, a single-clock cycle typically needs a **multiple of 4** edges so the clock phase closes back onto cycle entry (`concrete_lasso`).
- **`vig_prefix_trace`**: Instead of graph prefix edges, embed input stimuli directly. For example, `vig_prefix_trace="init: @clk=0, req=0; 200*; @clk req=1; 3*"` starts at phase 0, holds for 200 global steps, then drives `req` and holds for three more. You can discover stimuli with Verilator: paste the deltas here, then use `vig_cycle` (optionally with `vig_recurrent`) for an SMT round from the checked entry state. No external trace file is read. Concrete steps do not count toward the 128-step query limit; the combined limit remains 8192.
- **`vig_cycle_trace`**: Replace `vig_cycle` with a nonempty trace to replay and close *every* boundary rail, including clocks, memories and histories, and check acceptance on the cycle. No nodes or edges are needed. Both trace strings accept `;` or newline separators and `#` or `//` line comments. Each directive is `[N*] [@clk1,clk2] [input=literal,...]`; `1*` is one unchanged-input step. By default all clocks advance and omitted inputs hold. Use decimal, `0x`, `0b` or SV literals. A leading `init:` may constrain inputs, registers, locals, array defaults/elements, `@clk` phases and `@clk.gap`; put it in the cycle only for an empty prefix. These settings must satisfy initialization; relational startup may require a solver query.
- **`vig_recurrent="Trap"`**: Optional `vig_node` predicate; the prefix must reach `Trap` at cycle entry, and **every** legal state in `Trap` must admit a bad round back into `Trap`. Requires at most one `fg`-bearing branch per Streett constraint.
- **`vig_prefix` & checkpoint alignment** (omit for empty):
  - Frame 0 of segment 0 asserts `initial`. For long prefixes, split into `;`-separated segments meeting at `vig_node` checkpoints (`last.to == next.from`).
  - `prefix_entry` checks startup reachability through segment 0 to a state satisfying `Checkpoint(pre) && step` (`Sat` = reachable).
  - Each subsequent obligation (`prefix_segment`, `region_entry`, `checkpoint_lasso`, `region_without_bad_round`) checks `∃ entry ∈ Source(pre) && step . ∀ local . ¬extension` (`Unsat` = every legal state in `Source` can continue; `Sat` = some legal state in `Source` has no extension), dropping all earlier prefix frames.
- **Checkpoint `Sat` diagnostics**: When any extension obligation returns `Sat`, inspect its **`bad_entry_state`** alongside **`reached_state`** on `prefix_entry` (or initial `region_entry`). Comparing the two shows the exact RTL signals, histories, or ghosts that diverged so you can tighten the checkpoint predicate or adjust the route.
- **Fairness**: A bad suffix must hold all `unit_suffix` predicates at every sample, recur on every `unit_justice` predicate, and satisfy at least one branch of each `streett_assumptions` entry (`fg` at every suffix sample, each `gf` recurring).

## Fast Concrete RTL Simulation (Optional Exploration)

When exploring a large RTL design (reset/clear length, FSM transitions, handshake timing, or concrete stimulus behavior), check `simulation` in `../../rtl/index.json` (`verilator` path and ready-to-use filelist `../../rtl/sim.f`):

```bash
mkdir -p sim/tmp
TMPDIR="$PWD/sim/tmp" <verilator> --binary -j 4 --no-assert -Wno-fatal \
  --Mdir sim/obj --top-module tb -f ../../rtl/sim.f sim/tb.sv
./sim/obj/Vtb
```

Write a small SystemVerilog testbench `sim/tb.sv` instantiating the top module from `../../rtl/index.json`, applying the reset/clock sequence from `../../rtl/startup.json` (if present), driving concrete inputs, and printing internal signals with `$display`. Always set `TMPDIR` inside the current workspace (e.g. `sim/tmp`). If an `env.sv` assertion line is unsupported by Verilator, instantiate the DUT directly or omit that file in a local copy under `sim/`. Simulation is 2-state concrete exploration only; final verification always uses the host checker on `candidate.txt`.
