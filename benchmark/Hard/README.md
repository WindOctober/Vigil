# Vigil Hard Liveness Benchmark Suite (30 Cases)

`cases/H01_*` through `cases/H30_*` form a self-contained suite of **30 industrial-scale RTL liveness benchmarks** using Vigil's `vigil.toml` (`version = 1`) manifest format.

## Selection & Integrity Principles

- **Zero duplicates**: Disjoint from all 310 Tier-1 `../Liveness/cases/LIV-*` `(top, target)` pairs and internally deduplicated.
- **Zero commercial VIP substitution**: No case replaces proprietary verification IP (`axi4_master`, closed scoreboards, etc.) with synthetic substitutes. Cases either bind verbatim open-source upstream FPV assertions/monitors or apply minimal port-level protocol fairness to pure open-source RTL.
- **Native Vigil compatibility**: All 30 cases pass `vigil --case <dir>/vigil.toml --describe-logic` and universal transition/coverage checks (`--verify-abstraction`) without engine hacks.
- **Multi-clock & scaling coverage**: Includes **9 multi-clock / CDC cases** (7 ratio-independent under `progress = true`, plus 2 bounded-interval cases using `[clock.interval]`) and **10+ independent open-source hardware repositories** (BedRock-RTL, OpenTitan, Adams Bridge, PULP AXI & `common_cells`, CVA6, HPDcache, BlackParrot, ZipCPU, `verilog-axis`).

## Catalog (30 Cases)

| ID | Suite / Repo | Top → Target | Clocks | Assertion Origin | Scaling / Key Knobs |
| :--- | :--- | :--- | :---: | :--- | :--- |
| `H01_bedrock_shared_fifo` | `bedrock-rtl` | `br_fifo_shared_dynamic_flops` → `no_deadlock_pop_a` | 1 | Upstream FPV | `NumFifos`, `Depth`, `Width` |
| `H02_bedrock_arb_weighted` | `bedrock-rtl` | `br_arb_weighted` → `service_lane2` | 1 | Upstream FPV | `NumRequesters`, `MaxWeight` |
| `H03_bedrock_vc_credit` | `bedrock-rtl` | `br_flow_vc` → `push_valid_deadlock_a` | 1 | Upstream FPV | `NumVcs`, `MaxCredit` |
| `H04_pulp_axi_xbar` | `pulp-axi` | `h` (`axi_xbar`) → `watched_ar_finishes` | 1 | Protocol contract | `NoSlvPorts`, `NoMstPorts`, `MaxTxns` |
| `H05_hpdcache_miss` | `hpdcache` | `h` (`hpdcache_miss_handler`) → `allocated_miss_returns` | 1 | Protocol contract | MSHR / cache config |
| `H06_bp_cce` | `black-parrot` | `h` (`bp_cce_fsm`) → `invalidation_wave_finishes` | 1 | Protocol contract | `bp_params_p` (48 files) |
| `H07_cva6_scoreboard` | `cva6` | `h` (`scoreboard`) → `issued_occurrence_resolves` | 1 | Protocol contract | `NR_ENTRIES` |
| `H08_cva6_wt_dcache_missunit` | `cva6` | `h` (`wt_dcache_missunit`) → `flush_ack_after_request` | 1 | Protocol contract | Cache set/way config |
| `H09_ot_sha3pad` | `opentitan` | `sha3_pad` → `ProcessToRun_A` | 1 | Upstream FPV | `EnMasking` |
| `H10_abr_sampler` | `adams-bridge` | `abr_sampler_top` → `a_liveness_sampler_busy` | 1 | Upstream FPV | 1600-bit Keccak + `SRAM_LATENCY` |
| `H11_abr_sha3pad` | `adams-bridge` | `abr_sha3` → `assert_data_ordering_and_integrity_liveness` | 1 | Upstream FPV | `EnMasking`, `Width` |
| `H12_ot_reg_cdc_arb` | `opentitan` | `prim_reg_cdc_arb` → `UpdateTimeout_A` | 2 | Upstream FPV | `DataWidth` |
| `H13_ot_pwrmgr` | `opentitan` | `pwrmgr_slow_fsm` → `wake_reaches_idle` | 1 | Protocol contract | Power-domain slow FSM |
| `H14_bedrock_cdc_fifo` | `bedrock-rtl` | `br_cdc_fifo_flops` → `no_deadlock_pop_a` | 3 (interval) | Upstream FPV | `Depth`, `Width`, `NumSyncStages` |
| `H15_bedrock_cdc_autoupdate` | `bedrock-rtl` | `br_cdc_stable_data_autoupdate` → `src_ready_liveness_a` | 3 (interval) | Upstream FPV | `Width`, `NumSyncStages` |
| `H16_abr_keccak_round` | `adams-bridge` | `abr_keccak_round` → `assert_keccak_round_phase1_eventually_left` | 1 | Upstream FPV (proved) | `Width=100/400/1600`, `EnMasking=1` |
| `H17_bedrock_pstatic_fifo` | `bedrock-rtl` | `br_fifo_shared_pstatic_flops` → `no_deadlock_pop_a` | 1 | Upstream FPV | `NumFifos=4`, `Depth=8/16/32`, `Width=8` |
| `H18_pulp_cdc_2phase` | `common_cells` | `cc_cdc_2phase` → `source_rearms` | 2 (indep.) | Protocol contract | `SyncStages=2/3/4` |
| `H19_pulp_cdc_fifo_gray` | `common_cells` | `cc_cdc_fifo_gray` → `source_space_returns` | 2 (indep.) | Protocol contract | `LogDepth=2/3/4`, `Width=8`, `SyncStages` |
| `H20_ot_prim_edn_req` | `opentitan` | `prim_edn_req` → `entropy_request_completes` | 2 (indep.) | Protocol contract | `OutWidth=64/128/256` |
| `H21_pulp_cdc_reset_ctrlr` | `common_cells` | `reset_ctrlr_case` (`cc_cdc_reset_ctrlr`) → `clear_then_resume` | 2 (indep.) | Protocol contract | `SyncStages=2/3/4` |
| `H22_bedrock_burst_mux` | `bedrock-rtl` | `br_flow_burst_mux_lru_stable` → `serve_lane_2` | 1 | Protocol contract | `NumFlows=2/4/8`, `Width=8` |
| `H23_zipcpu_wbxbar` | `wb2axip` | `wbxbar` → `no_starve_30` (negative control) | 1 | Protocol contract | `NM`, `NS`, `LGMAXBURST` |
| `H24_pulp_four_phase` | `common_cells` | `four_phase_env` (`cc_cdc_4phase`) → `four_phase_ack` | 2 (indep.) | Protocol contract | `Width`, `SyncStages` |
| `H25_pulp_axi_cdc` | `pulp-axi` | `axi_cdc_env` (`axi_cdc`) → `read_round_trip` | 2 (indep.) | Protocol contract | `LogDepth`, `SyncStages` |
| `H26_ot_tlul_sram` | `opentitan` | `tlul_adapter_sram` → `legalAOpcodeErr_A` | 1 | Upstream FPV | `Outstanding`, `SramAw`, `SramDw` |
| `H27_zipcpu_divide` | `zipcpu` | `div` → `divide_retires` | 1 | Protocol contract | `BW=32`, `LGBW=5` |
| `H28_axis_pipeline_fifo` | `verilog-axis` | `axis_pipeline_fifo` → `tagged_tail_drains` | 1 | Protocol contract | `LENGTH`, `DATA_WIDTH`, `ID_WIDTH` |
| `H29_pulp_ax_fragmenter` | `pulp-axi` | `ax_fragment_env` (`axi_burst_splitter_gran_ax_chan`) → `final_fragment_transfers` | 1 | Protocol contract | `MaxTxns`, `FragmentBeats` |
| `H30_abr_skdecode` | `adams-bridge` | `skdecode_ctrl` → `fresh_decode_finishes` | 1 | Protocol contract | `MLDSA_N`, `K`, `L` |

## Usage

```bash
# Inspect exported logic and AP bindings
Vigil/target/release/vigil --case Vigil/benchmark/Hard/cases/H16_abr_keccak_round/vigil.toml --describe-logic

# Run full end-to-end proof/refutation search
Vigil/target/release/vigil --case Vigil/benchmark/Hard/cases/H16_abr_keccak_round/vigil.toml --nuxmv Vigil/.envs/nuxmv/bin/nuXmv --prove
```
