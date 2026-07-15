#!/usr/bin/env python3
"""Build the canonical source manifests consumed by numbered liveness cases."""

from __future__ import annotations

import csv
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MANIFEST_DIR = ROOT / "manifests"
SOURCE_LOCK = json.loads((ROOT / "sources.lock.json").read_text(encoding="utf-8"))

CASE_FIELDS = [
    "case_id",
    "suite",
    "design",
    "top",
    "rtl_file",
    "property_file",
    "property_label",
    "property_role",
    "property_form",
    "clock",
    "reset_or_disable",
    "source_line",
    "baseline_status",
    "baseline_tool",
    "baseline_source",
    "parse_files",
    "slang_args",
    "notes",
]


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def locked_commit(path: Path) -> str:
    suite = path.parent.name
    try:
        return str(SOURCE_LOCK["sources"][suite]["commit"])
    except KeyError as error:
        raise ValueError(f"missing source lock for vendored suite {suite}") from error


def write_csv(name: str, fieldnames: list[str], rows: list[dict[str, object]]) -> None:
    MANIFEST_DIR.mkdir(parents=True, exist_ok=True)
    with (MANIFEST_DIR / name).open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def load_neuralmc_source_specs(root: Path) -> dict[tuple[str, int], dict[str, str]]:
    specs: dict[tuple[str, int], dict[str, str]] = {}
    aliases = {"uart": "uart_transmit"}
    experiments = root / "NeurIPS25" / "Experiments" / "Liveness"

    for path in sorted(experiments.glob("[0-9]*_*.py")):
        match = re.fullmatch(r"(\d+)_(.+)", path.stem)
        if not match:
            continue
        property_id = int(match.group(1))
        family = aliases.get(match.group(2), match.group(2))
        text = path.read_text(encoding="utf-8")
        short_match = re.search(r'^specTXT\s*=\s*"([^"]+)"', text, re.MULTILINE)
        ltl_match = re.search(r'^LTLSpec\s*=\s*"([^"]+)"', text, re.MULTILINE)
        if not short_match or not ltl_match:
            raise ValueError(f"cannot extract source specification from {path}")
        specs[(family, property_id)] = {
            "source_property": short_match.group(1),
            "source_ltl": ltl_match.group(1),
            "experiment_driver": relative(path),
        }
    return specs


def build_neuralmc_manifest() -> tuple[list[dict[str, object]], dict[str, object]]:
    root = ROOT / "neuralmc" / "upstream"
    source_root = root / "Benchmarks"
    source_specs = load_neuralmc_source_specs(root)
    specs_by_family: dict[str, list[tuple[int, dict[str, str]]]] = {}
    for (family, property_id), spec in source_specs.items():
        specs_by_family.setdefault(family, []).append((property_id, spec))
    rows: list[dict[str, object]] = []

    for source_path in sorted(source_root.glob("*.sv")):
        design = source_path.stem
        design_match = re.fullmatch(r"(.+)_(\d+)", design)
        if not design_match:
            raise ValueError(f"cannot split NeuralMC design variant: {design}")
        family = design_match.group(1)
        variant = int(design_match.group(2))
        family_specs = specs_by_family.get(family, [])
        if not family_specs:
            raise ValueError(f"missing source-level LTL family for {source_path.name}")

        for property_id, source_spec in sorted(family_specs):
            case_id = f"{design}_spc{property_id}"
            rows.append(
                {
                    "case_id": case_id,
                    "family": family,
                    "variant": variant,
                    "property_id": property_id,
                    "source_sv": relative(source_path),
                    "source_property": source_spec["source_property"],
                    "source_ltl": source_spec["source_ltl"],
                    "normalized_sva": "neuralmc/normalized/property_templates.sv",
                    "normalized_sva_module": (
                        f"vigil_neuralmc_{family.lower()}_spc{property_id}"
                    ),
                    "experiment_driver": source_spec["experiment_driver"],
                }
            )

    expected_cases = 219
    source_designs = len(list(source_root.glob("*.sv")))
    template_path = ROOT / "neuralmc" / "normalized" / "property_templates.sv"
    template_modules = set(
        re.findall(
            r"\bmodule\s+(vigil_neuralmc_[A-Za-z0-9_]+)",
            template_path.read_text(encoding="utf-8"),
        )
    )
    referenced_templates = {str(row["normalized_sva_module"]) for row in rows}
    if len(rows) != expected_cases or source_designs != 166:
        raise ValueError(
            f"unexpected NeuralMC inventory: {len(rows)} cases, {source_designs} designs"
        )
    if len(template_modules) != 15 or referenced_templates != template_modules:
        raise ValueError(
            "NeuralMC normalized SVA templates do not match manifest references"
        )

    write_csv(
        "neuralmc.csv",
        [
            "case_id",
            "family",
            "variant",
            "property_id",
            "source_sv",
            "source_property",
            "source_ltl",
            "normalized_sva",
            "normalized_sva_module",
            "experiment_driver",
        ],
        rows,
    )
    return rows, {
        "upstream_commit": locked_commit(root),
        "license": "BSD-3-Clause",
        "source_designs": source_designs,
        "liveness_cases": len(rows),
        "families": len({row["family"] for row in rows}),
        "normalized_sva_templates": len(template_modules),
    }


def strip_sv_comments(text: str) -> str:
    """Remove comments while retaining newlines and character offsets."""

    def blank(match: re.Match[str]) -> str:
        return "".join("\n" if char == "\n" else " " for char in match.group(0))

    text = re.sub(r"/\*.*?\*/", blank, text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", blank, text)


def build_caliptra_ecc_manifest() -> tuple[list[dict[str, object]], dict[str, object]]:
    root = ROOT / "caliptra-ecc" / "upstream"
    baseline_pdf = relative(root / "src/ecc/formal/fv_ecc_block_overview.pdf")
    property_root = root / "src/ecc/formal/properties"
    targets = {
        "fv_ecc_dsa_ctrl.sv": {
            "design": "ecc-dsa-ctrl",
            "top": "ecc_dsa_ctrl",
            "rtl": root / "src/ecc/rtl/ecc_dsa_ctrl.sv",
            "clock": "clk",
            "templates": {
                "counter_const_liveness_p",
                "sequence_valid_p",
                "counter_liveness_p",
                "wr_core_addr_eventually_in_memory_p",
            },
        },
        "fv_ecc_pm_ctrl_abstract.sv": {
            "design": "ecc-pm-ctrl",
            "top": "ecc_pm_ctrl",
            "rtl": root / "src/ecc/rtl/ecc_pm_ctrl.sv",
            "clock": "clk",
            "templates": {"liveness_p"},
        },
        "fv_ecc_hmac_drbg_interface.sv": {
            "design": "ecc-hmac-drbg-interface",
            "top": "ecc_hmac_drbg_interface",
            "rtl": root / "src/ecc/rtl/ecc_hmac_drbg_interface.sv",
            "clock": "clk",
            "templates": {"ready_liveliness_p"},
        },
    }
    published_holds = {
        ("fv_ecc_pm_ctrl_abstract.sv", "counter_ver_p0_b_liveness_a"),
        ("fv_ecc_pm_ctrl_abstract.sv", "counter_ver_p2_a_liveness_a"),
        ("fv_ecc_hmac_drbg_interface.sv", "ready_liveliness_a"),
    }
    rows: list[dict[str, object]] = []
    operator_occurrences = 0

    for filename, target in targets.items():
        path = property_root / filename
        text = path.read_text(encoding="utf-8")
        operator_occurrences += len(re.findall(r"\bs_eventually\b", text))
        for line_number, line in enumerate(text.splitlines(), start=1):
            if "assert property" not in line or not any(
                template in line for template in target["templates"]
            ):
                continue
            label_match = re.match(r"\s*([A-Za-z_][A-Za-z0-9_$]*)\s*:", line)
            if not label_match:
                raise ValueError(f"cannot extract Caliptra assertion label: {path}:{line_number}")
            label = label_match.group(1)
            disable_match = re.search(r"disable\s+iff\((.*?)\)\s*[A-Za-z_]", line)
            status = "holds" if (filename, label) in published_holds else "no_convergence"
            rows.append(
                {
                    "case_id": f"caliptra-ecc.{target['design']}.{label}",
                    "suite": "caliptra-ecc",
                    "design": target["design"],
                    "top": target["top"],
                    "rtl_file": relative(target["rtl"]),
                    "property_file": relative(path),
                    "property_label": label,
                    "property_role": "assert",
                    "property_form": "s_eventually",
                    "clock": target["clock"],
                    "reset_or_disable": disable_match.group(1) if disable_match else "source_defined",
                    "source_line": line_number,
                    "baseline_status": status,
                    "baseline_tool": "commercial_formal_unspecified",
                    "baseline_source": baseline_pdf,
                    "parse_files": json.dumps([relative(path)]),
                    "slang_args": json.dumps([]),
                    "notes": "Published block-level result; no_convergence is not a counterexample.",
                }
            )

    rows.sort(key=lambda row: str(row["case_id"]))
    if len(rows) != 26 or operator_occurrences != 6:
        raise ValueError(
            f"unexpected Caliptra ECC inventory: {len(rows)} cases, "
            f"{operator_occurrences} s_eventually operators"
        )
    write_csv("caliptra-ecc.csv", CASE_FIELDS, rows)
    return rows, {
        "upstream_commit": locked_commit(root),
        "license": "Apache-2.0",
        "liveness_files": len(targets),
        "liveness_cases": len(rows),
        "s_eventually_occurrences": operator_occurrences,
        "published_holds": sum(row["baseline_status"] == "holds" for row in rows),
        "published_no_convergence": sum(
            row["baseline_status"] == "no_convergence" for row in rows
        ),
    }


def opentitan_core_for(path: Path, root: Path) -> str:
    text = path.as_posix()
    if "top_earlgrey/ip_autogen/alert_handler" in text:
        core = root / (
            "hw/top_earlgrey/ip_autogen/alert_handler/fpv/"
            "alert_handler_esc_timer_fpv.core"
        )
    elif "prim_alert_rxtx_async_assert_fpv" in text:
        core = root / "hw/ip/prim/fpv/prim_alert_rxtx_async_fpv.core"
    elif "prim_alert_rxtx_assert_fpv" in text:
        core = root / "hw/ip/prim/fpv/prim_alert_rxtx_fpv.core"
    elif "prim_esc_rxtx_assert_fpv" in text:
        core = root / "hw/ip/prim/fpv/prim_esc_rxtx_fpv.core"
    elif "prim_arbiter_ppc" in text:
        core = root / "hw/ip/prim/fpv/prim_arbiter_ppc_fpv.core"
    elif "prim_arbiter_tree" in text:
        core = root / "hw/ip/prim/fpv/prim_arbiter_tree_fpv.core"
    elif "prim_reg_cdc" in text:
        core = root / "hw/ip/prim/prim_subreg.core"
    elif "tlul_assert" in text:
        core = root / "hw/ip/tlul/common.core"
    else:
        raise ValueError(f"no OpenTitan core mapping for {path}")
    if not core.is_file():
        raise FileNotFoundError(core)
    return relative(core)


def build_opentitan_fpv_manifest() -> tuple[list[dict[str, object]], dict[str, object]]:
    root = ROOT / "opentitan-fpv" / "upstream"
    scan_roots = [
        root / "hw/ip/prim/fpv",
        root / "hw/ip/prim/rtl",
        root / "hw/ip/tlul/rtl",
        root / "hw/top_earlgrey/ip_autogen/alert_handler/fpv",
    ]
    include_arg = "-Iopentitan-fpv/upstream/hw/ip/prim/rtl"
    token_pattern = re.compile(
        r"\bs_eventually\b|strong\s*\(\s*##\[[^\]]*\$[^\]]*\]"
    )
    macro_pattern = re.compile(
        r"`(?P<kind>ASSERT(?:_[A-Za-z0-9_]+)?|ASSUME(?:_[A-Za-z0-9_]+)?)"
        r"\s*\(\s*(?P<label>[A-Za-z_][A-Za-z0-9_$]*)"
    )
    native_pattern = re.compile(
        r"(?P<label>[A-Za-z_][A-Za-z0-9_$]*)\s*:\s*"
        r"(?P<kind>assert|assume)\s+property"
    )
    rows: list[dict[str, object]] = []

    paths = sorted(
        {
            path
            for scan_root in scan_roots
            for path in scan_root.rglob("*")
            if path.suffix in {".sv", ".svh"}
        }
    )
    for path in paths:
        text = path.read_text(encoding="utf-8", errors="replace")
        clean = strip_sv_comments(text)
        declarations: list[tuple[int, str, str]] = []
        for match in macro_pattern.finditer(clean):
            kind = match.group("kind")
            role = "assume" if kind.startswith("ASSUME") else "assert"
            declarations.append((match.start(), match.group("label"), role))
        for match in native_pattern.finditer(clean):
            declarations.append((match.start(), match.group("label"), match.group("kind")))
        declarations.sort()
        if not declarations:
            continue

        module_match = re.search(r"\bmodule\s+([A-Za-z_][A-Za-z0-9_$]*)", clean)
        design = path.stem.replace("_assert_fpv", "")
        occurrence_by_label: dict[str, int] = {}
        for token in token_pattern.finditer(clean):
            candidates = [declaration for declaration in declarations if declaration[0] < token.start()]
            if not candidates:
                raise ValueError(f"cannot associate OpenTitan liveness token: {path}")
            _, label, role = candidates[-1]
            occurrence_by_label[label] = occurrence_by_label.get(label, 0) + 1
            suffix = (
                ""
                if occurrence_by_label[label] == 1
                else f".occ{occurrence_by_label[label]}"
            )
            form = "s_eventually" if token.group(0).startswith("s_eventually") else "strong_unbounded_delay"
            rows.append(
                {
                    "case_id": f"opentitan-fpv.{design}.{label}{suffix}",
                    "suite": "opentitan-fpv",
                    "design": design,
                    "top": module_match.group(1) if module_match else design,
                    "rtl_file": relative(path),
                    "property_file": relative(path),
                    "property_label": label,
                    "property_role": role,
                    "property_form": form,
                    "clock": "clk_src_i" if "prim_reg_cdc" in path.name else "clk_i",
                    "reset_or_disable": "source_defined",
                    "source_line": clean.count("\n", 0, token.start()) + 1,
                    "baseline_status": "configured_no_public_result",
                    "baseline_tool": "JasperGold/VC Formal",
                    "baseline_source": "opentitan-fpv/upstream/hw/formal",
                    "parse_files": json.dumps([relative(path)]),
                    "slang_args": json.dumps(["--compat", "vcs", include_arg]),
                    "notes": "Active source property at Earlgrey-PROD-M6.",
                    "core_file": opentitan_core_for(path, root),
                }
            )

    rows.sort(key=lambda row: str(row["case_id"]))
    if (
        len(rows) != 21
        or len({row["property_file"] for row in rows}) != 9
        or sum(row["property_role"] == "assert" for row in rows) != 20
        or sum(row["property_role"] == "assume" for row in rows) != 1
    ):
        raise ValueError(
            "unexpected OpenTitan FPV inventory: "
            f"{len(rows)} constructs in {len({row['property_file'] for row in rows})} files"
        )
    write_csv("opentitan-fpv.csv", CASE_FIELDS + ["core_file"], rows)
    return rows, {
        "upstream_commit": locked_commit(root),
        "upstream_tag": "Earlgrey-PROD-M6",
        "license": "Apache-2.0",
        "liveness_files": len({row["property_file"] for row in rows}),
        "temporal_constructs": len(rows),
        "assert_liveness": sum(row["property_role"] == "assert" for row in rows),
        "assume_liveness": sum(row["property_role"] == "assume" for row in rows),
        "s_eventually": sum(row["property_form"] == "s_eventually" for row in rows),
        "strong_unbounded_delay": sum(
            row["property_form"] == "strong_unbounded_delay" for row in rows
        ),
    }


def build_avr_liveness_manifest() -> tuple[list[dict[str, object]], dict[str, object]]:
    root = ROOT / "avr-liveness" / "upstream"
    tree_source_path = root / "tests/opensource/h_TreeArb/main.sv"
    tree_source = relative(tree_source_path)
    tree_normalized = "avr-liveness/normalized/tree_arb_rtl.sv"
    tree_checker = "avr-liveness/normalized/tree_arb_liveness.sv"
    expected_tree = re.sub(
        r"(?m)^(\s*)cell(\s+C[0-9]_[0-9]\s*\()",
        r"\1arb_cell\2",
        tree_source_path.read_text(encoding="utf-8"),
    ).replace("module cell (", "module arb_cell (")
    actual_tree = (ROOT / tree_normalized).read_text(encoding="utf-8")
    if actual_tree != expected_tree:
        raise ValueError("AVR TreeArb normalized RTL has changes beyond cell -> arb_cell")
    rows: list[dict[str, object]] = []
    for client in range(8):
        rows.append(
            {
                "case_id": f"avr-liveness.tree-arb.client{client}",
                "suite": "avr-liveness",
                "design": "h_TreeArb",
                "top": "main",
                "rtl_file": tree_source,
                "property_file": tree_checker,
                "property_label": f"NoStarvation{client}_A",
                "property_role": "assert",
                "property_form": "normalized_s_eventually",
                "clock": "clk",
                "reset_or_disable": "none",
                "source_line": 82 + client,
                "baseline_status": "pass_with_fairness",
                "baseline_tool": "legacy_upstream_unspecified",
                "baseline_source": tree_source,
                "parse_files": json.dumps([tree_normalized, tree_checker]),
                "slang_args": json.dumps([]),
                "notes": "Vigil checker explicitly assumes eventual lock release via choice input.",
            }
        )

    vending_source_path = root / "tests/opensource/h_Vending/main.sv"
    vending_source = relative(vending_source_path)
    vending_normalized = "avr-liveness/normalized/vending_rtl.sv"
    vending_checker = "avr-liveness/normalized/vending_liveness.sv"
    expected_vending = (
        vending_source_path.read_text(encoding="utf-8")
        .replace("BITS'd0", "BITS'(0)")
        .replace("BITS'd1", "BITS'(1)")
    )
    actual_vending = (ROOT / vending_normalized).read_text(encoding="utf-8")
    if actual_vending != expected_vending:
        raise ValueError("AVR Vending normalized RTL has changes beyond sized literals")
    rows.append(
        {
            "case_id": "avr-liveness.vending.beverage-eventually",
            "suite": "avr-liveness",
            "design": "h_Vending",
            "top": "main",
            "rtl_file": vending_source,
            "property_file": vending_checker,
            "property_label": "BeverageEventually_A",
            "property_role": "assert",
            "property_form": "normalized_s_eventually",
            "clock": "clock",
            "reset_or_disable": "none",
            "source_line": 50,
            "baseline_status": "pass",
            "baseline_tool": "legacy_upstream_unspecified",
            "baseline_source": vending_source,
            "parse_files": json.dumps([vending_normalized, vending_checker]),
            "slang_args": json.dumps([]),
            "notes": "Normalized from the upstream commented ##[0:$] property.",
        }
    )

    unidec_source = relative(root / "tests/opensource/v_Unidec/main.sv")
    unidec_checker = "avr-liveness/normalized/unidec_liveness.sv"
    rows.append(
        {
            "case_id": "avr-liveness.unidec.trap-eventually",
            "suite": "avr-liveness",
            "design": "v_Unidec",
            "top": "main",
            "rtl_file": unidec_source,
            "property_file": unidec_checker,
            "property_label": "TrapEventually_A",
            "property_role": "assert",
            "property_form": "normalized_s_eventually",
            "clock": "clk",
            "reset_or_disable": "none",
            "source_line": 167,
            "baseline_status": "fail",
            "baseline_tool": "legacy_upstream_unspecified",
            "baseline_source": unidec_source,
            "parse_files": json.dumps([unidec_source, unidec_checker]),
            "slang_args": json.dumps([]),
            "notes": "Upstream labels the eventual-trap property FAILING.",
        }
    )

    if len(rows) != 10:
        raise ValueError(f"unexpected AVR liveness inventory: {len(rows)} cases")
    write_csv("avr-liveness.csv", CASE_FIELDS, rows)
    return rows, {
        "upstream_commit": locked_commit(root),
        "license": "GPL-3.0",
        "source_designs": 3,
        "liveness_cases": len(rows),
        "pass": 1,
        "pass_with_fairness": 8,
        "fail": 1,
    }


def main() -> None:
    build_neuralmc_manifest()
    build_caliptra_ecc_manifest()
    build_opentitan_fpv_manifest()
    build_avr_liveness_manifest()


if __name__ == "__main__":
    main()
