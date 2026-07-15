#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
collection="$root/benchmark/Liveness"
slang="$root/tools/slang-v11.0/bin/slang"
jobs=${VIGIL_JOBS:-8}

python3 "$collection/tools/validate_snapshot.py"
python3 "$collection/tools/build_inventory.py"
python3 "$collection/tools/build_cases.py"

echo "[1/9] NeuralMC: parsing 166 source designs"
find "$collection/neuralmc/upstream/Benchmarks" -maxdepth 1 -type f -name '*.sv' -print0 |
  xargs -0 -n1 -P"$jobs" "$slang" --std 1800-2023 --parse-only
"$slang" \
  --std 1800-2023 \
  --parse-only \
  "$collection/neuralmc/normalized/property_templates.sv"

echo "[2/9] BedRock-RTL: parsing the exact 195-file SystemVerilog closure"
mapfile -t bedrock_files < <(
  find "$collection/bedrock-rtl/upstream" -type f -name '*.sv' -print | sort
)
mapfile -t include_dirs < <(
  find "$collection/bedrock-rtl/upstream" -type f -name '*.svh' -printf '%h\n' | sort -u
)
include_args=()
for directory in "${include_dirs[@]}"; do
  include_args+=("-I$directory")
done
"$slang" \
  --std 1800-2023 \
  --compat vcs \
  --parse-only \
  -DBR_ASSERT_ON \
  -DBR_ENABLE_FPV \
  "${include_args[@]}" \
  "${bedrock_files[@]}"

echo "[3/9] AutoSVA: parsing active normalized monitors"
temp_sby=$(mktemp --suffix=.sv)
trap 'rm -f "$temp_sby"' EXIT
"$slang" \
  --std 1800-2023 \
  --compat vcs \
  --parse-only \
  "$collection/autosva/upstream/ft_fifo/sva/fifo_prop.sv" \
  "$collection/autosva/upstream/ft_mmu/sva/mmu_prop.sv" \
  "$collection/autosva/normalized/ft_ptw/ptw_prop.sv" \
  "$collection/autosva/upstream/ft_tlb/sva/tlb_prop.sv"

echo "[4/9] SymbiYosys: parsing official native and embedded SVA examples"
"$slang" \
  --std 1800-2023 \
  --parse-only \
  -DFORMAL \
  "$collection/symbiyosys/upstream/docs/examples/demos/fib.sv"
awk 'copy { print } /^\[file top\.sv\]$/ { copy = 1 }' \
  "$collection/symbiyosys/upstream/tests/regression/aiger_options.sby" >"$temp_sby"
"$slang" --std 1800-2023 --parse-only "$temp_sby"

echo "[5/9] Caliptra ECC: parsing the three liveness property modules"
"$slang" \
  --std 1800-2023 \
  --parse-only \
  "$collection/caliptra-ecc/upstream/src/ecc/formal/properties/fv_ecc_dsa_ctrl.sv" \
  "$collection/caliptra-ecc/upstream/src/ecc/formal/properties/fv_ecc_pm_ctrl_abstract.sv" \
  "$collection/caliptra-ecc/upstream/src/ecc/formal/properties/fv_ecc_hmac_drbg_interface.sv"

echo "[6/9] AutoSVA CVA6: elaborating the MMU/PTW/TLB source closure"
cva6_files=(
  "$collection/autosva-cva6/upstream/include/riscv_pkg.sv"
  "$collection/autosva-cva6/upstream/src/riscv-dbg/src/dm_pkg.sv"
  "$collection/autosva-cva6/upstream/include/ariane_pkg.sv"
  "$collection/autosva-cva6/upstream/src/common_cells/src/lzc.sv"
  "$collection/autosva-cva6/upstream/src/pmp/src/pmp_entry.sv"
  "$collection/autosva-cva6/upstream/src/pmp/src/pmp.sv"
  "$collection/autosva-cva6/upstream/src/tlb.sv"
  "$collection/autosva-cva6/upstream/src/ptw.sv"
  "$collection/autosva-cva6/upstream/src/mmu.sv"
)
for top in tlb ptw mmu; do
  "$slang" \
    --std 1800-2023 \
    -Wno-implicit-port-type-mismatch \
    --top "$top" \
    "${cva6_files[@]}"
done

echo "[7/9] OpenTitan FPV: parsing the exact 46-file SystemVerilog closure"
mapfile -t opentitan_files < <(
  find "$collection/opentitan-fpv/upstream" \
    -type f -name '*.sv' \
    ! -name 'prim_assert.sv' \
    ! -name 'prim_flop_macros.sv' \
    -print | sort
)
"$slang" \
  --std 1800-2023 \
  --compat vcs \
  --single-unit \
  --parse-only \
  -DFPV_ON \
  -I"$collection/opentitan-fpv/upstream/hw/ip/prim/rtl" \
  "$collection/opentitan-fpv/upstream/hw/ip/prim/rtl/prim_assert.sv" \
  "$collection/opentitan-fpv/upstream/hw/ip/prim/rtl/prim_flop_macros.sv" \
  "${opentitan_files[@]}"

echo "[8/9] AVR: parsing normalized legacy RTL and explicit-clock properties"
"$slang" \
  --std 1800-2023 \
  --parse-only \
  "$collection/avr-liveness/normalized/tree_arb_rtl.sv" \
  "$collection/avr-liveness/normalized/tree_arb_liveness.sv"
"$slang" \
  --std 1800-2023 \
  --parse-only \
  "$collection/avr-liveness/normalized/vending_rtl.sv" \
  "$collection/avr-liveness/normalized/vending_liveness.sv"
"$slang" \
  --std 1800-2023 \
  --parse-only \
  "$collection/avr-liveness/upstream/tests/opensource/v_Unidec/main.sv" \
  "$collection/avr-liveness/normalized/unidec_liveness.sv"

echo "[9/9] Numbered cases: validating one-target directories and master index"
python3 "$collection/tools/validate_cases.py"

echo "All liveness inventory, source syntax, and numbered-case checks passed."
