#!/usr/bin/env python3
"""Generate one-target-per-directory liveness benchmark cases."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path
from typing import Any, Iterable


ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "cases"
MANIFESTS = ROOT / "manifests"
BEDROCK_CACHE = MANIFESTS / "bedrock-formal-configs.json"
SOURCE_LOCK = json.loads((ROOT / "sources.lock.json").read_text(encoding="utf-8"))
BEDROCK_SELECTION_POLICY = "property-family-lower-medoid-v1"
ID_MAP_POLICY = "canonical-bedrock-130-v1"
CASE_ID_PATTERN = re.compile(r"LIV-[0-9]{6}")
SUITE_ORDER = {
    "neuralmc": 0,
    "bedrock-rtl": 1,
    "autosva": 2,
    "symbiyosys": 3,
    "caliptra-ecc": 4,
    "opentitan-fpv": 5,
    "avr-liveness": 6,
}
INDEX_FIELDS = [
    "case_id",
    "semantic_key",
    "suite",
    "design",
    "top",
    "target_label",
    "target_language",
    "target_form",
    "property_file",
    "property_line",
    "parameters_json",
    "assumption_count",
    "baseline_status",
    "baseline_tools",
    "case_dir",
]


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def read_csv(name: str) -> list[dict[str, str]]:
    with (MANIFESTS / name).open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def locked_commit(path: Path) -> str:
    suite = path.parent.name
    try:
        return str(SOURCE_LOCK["sources"][suite]["commit"])
    except KeyError as error:
        raise ValueError(f"missing source lock for vendored suite {suite}") from error


def strip_sv_comments(text: str) -> str:
    """Blank comments while preserving offsets and line numbers."""

    def blank(match: re.Match[str]) -> str:
        return "".join("\n" if char == "\n" else " " for char in match.group(0))

    text = re.sub(r"/\*.*?\*/", blank, text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", blank, text)


def matching_paren(text: str, opening: int) -> int:
    depth = 0
    quote = ""
    escaped = False
    for index in range(opening, len(text)):
        char = text[index]
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            continue
        if char == '"':
            quote = char
            continue
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return index
    raise ValueError(f"unbalanced parenthesis at character {opening}")


def split_top_level(text: str) -> list[str]:
    parts: list[str] = []
    start = 0
    depths = {"(": 0, "[": 0, "{": 0}
    closing = {")": "(", "]": "[", "}": "{"}
    quote = ""
    escaped = False
    for index, char in enumerate(text):
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            continue
        if char == '"':
            quote = char
            continue
        if char in depths:
            depths[char] += 1
        elif char in closing:
            depths[closing[char]] -= 1
        elif char == "," and not any(depths.values()):
            parts.append(text[start:index].strip())
            start = index + 1
    parts.append(text[start:].strip())
    return parts


def classify_form(text: str) -> str:
    if re.search(r"strong\s*\(\s*##\[[^\]]*\$", text):
        return "strong_unbounded_delay"
    if "s_eventually" in text:
        return "s_eventually"
    if re.search(r"##\[[^\]]*\$", text):
        return "unbounded_delay"
    return "other"


def extract_macro_declarations(
    path: Path, macro_pattern: str
) -> list[dict[str, Any]]:
    original = path.read_text(encoding="utf-8", errors="replace")
    clean = strip_sv_comments(original)
    pattern = re.compile(r"`(?P<macro>" + macro_pattern + r")\s*\(")
    declarations: list[dict[str, Any]] = []
    for match in pattern.finditer(clean):
        opening = clean.find("(", match.start())
        closing = matching_paren(clean, opening)
        args = split_top_level(clean[opening + 1 : closing])
        if not args or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", args[0]):
            continue
        macro = match.group("macro")
        role = "assume" if "ASSUME" in macro else "assert"
        excerpt = original[match.start() : closing + 1].strip()
        declarations.append(
            {
                "label": args[0],
                "role": role,
                "macro": macro,
                "source_file": relative(path),
                "source_line": clean.count("\n", 0, match.start()) + 1,
                "form": classify_form(clean[match.start() : closing + 1]),
                "text": excerpt,
            }
        )
    return declarations


def extract_native_declarations(path: Path) -> list[dict[str, Any]]:
    original = path.read_text(encoding="utf-8", errors="replace")
    clean = strip_sv_comments(original)
    pattern = re.compile(
        r"(?P<label>[A-Za-z_][A-Za-z0-9_$]*)\s*:\s*"
        r"(?P<role>assert|assume)\s+property\s*\("
    )
    declarations: list[dict[str, Any]] = []
    for match in pattern.finditer(clean):
        opening = clean.find("(", match.start("role"))
        closing = matching_paren(clean, opening)
        end = closing + 1
        while end < len(clean) and clean[end].isspace() and clean[end] != "\n":
            end += 1
        if end < len(clean) and clean[end] == ";":
            end += 1
        declarations.append(
            {
                "label": match.group("label"),
                "role": match.group("role"),
                "macro": "native",
                "source_file": relative(path),
                "source_line": clean.count("\n", 0, match.start()) + 1,
                "form": classify_form(clean[match.start() : closing + 1]),
                "text": original[match.start() : end].strip(),
            }
        )
    return declarations


def assumption_refs(declarations: Iterable[dict[str, Any]]) -> list[dict[str, Any]]:
    refs = {
        (
            declaration["source_file"],
            int(declaration["source_line"]),
            declaration["label"],
        ): {
            "label": declaration["label"],
            "source_file": declaration["source_file"],
            "source_line": int(declaration["source_line"]),
            "form": declaration["form"],
        }
        for declaration in declarations
        if declaration["role"] == "assume"
    }
    return [refs[key] for key in sorted(refs)]


def find_declaration(
    declarations: Iterable[dict[str, Any]], label: str, role: str = "assert"
) -> dict[str, Any]:
    matches = [
        declaration
        for declaration in declarations
        if declaration["label"] == label and declaration["role"] == role
    ]
    if len(matches) != 1:
        raise ValueError(f"expected one {role} declaration for {label}, found {len(matches)}")
    return matches[0]


def base_case(
    *,
    semantic_key: str,
    suite: str,
    design: str,
    top: str,
    target: dict[str, Any],
    assumptions: list[dict[str, Any]],
    files: list[str],
    configuration: dict[str, Any],
    build: dict[str, Any],
    frontend: dict[str, Any],
    baseline: dict[str, Any],
    notes: list[str] | None = None,
    extra_files: dict[str, str] | None = None,
) -> dict[str, Any]:
    if target.get("role") != "assert":
        raise ValueError(f"case target must be an assertion: {semantic_key}")
    return {
        "schema_version": 1,
        "semantic_key": semantic_key,
        "suite": suite,
        "design": design,
        "top": top,
        "configuration": configuration,
        "target": target,
        "assumptions": assumptions,
        "inputs": {"files": files},
        "build": build,
        "frontend": frontend,
        "baseline": baseline,
        "notes": notes or [],
        "_extra_files": extra_files or {},
    }


def build_neuralmc_cases() -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []
    for row in read_csv("neuralmc.csv"):
        rtl_path = ROOT / row["source_sv"]
        clean = strip_sv_comments(rtl_path.read_text(encoding="utf-8"))
        module_match = re.search(r"\bmodule\s+([A-Za-z_][A-Za-z0-9_$]*)", clean)
        if not module_match:
            raise ValueError(f"missing NeuralMC top module in {rtl_path}")
        top = module_match.group(1)
        driver = ROOT / row["experiment_driver"]
        driver_text = driver.read_text(encoding="utf-8")
        ltl_line = next(
            index
            for index, line in enumerate(driver_text.splitlines(), start=1)
            if line.startswith("LTLSpec")
        )
        bind = (
            "// Generated by tools/build_cases.py.\n"
            f"bind {top} {row['normalized_sva_module']} "
            "u_vigil_liveness (.*);\n"
        )
        cases.append(
            base_case(
                semantic_key=f"neuralmc:{row['case_id']}",
                suite="neuralmc",
                design=row["case_id"].rsplit("_spc", 1)[0],
                top=top,
                target={
                    "role": "assert",
                    "label": "liveness_a",
                    "language": "LTL",
                    "form": "source_ltl",
                    "source_file": row["experiment_driver"],
                    "source_line": ltl_line,
                    "text": row["source_ltl"],
                    "natural_language": row["source_property"],
                    "normalized_sva_file": row["normalized_sva"],
                    "normalized_sva_module": row["normalized_sva_module"],
                },
                assumptions=[],
                files=[
                    row["source_sv"],
                    row["normalized_sva"],
                    "@CASE_DIR@/bind.sv",
                ],
                configuration={
                    "kind": "published_source_variant",
                    "family": row["family"],
                    "variant": int(row["variant"]),
                    "property_id": int(row["property_id"]),
                    "parameters": {},
                },
                build={
                    "kind": "source_files",
                    "upstream_driver": row["experiment_driver"],
                    "comparison_tools": ["NeuralMC", "nuXmv"],
                },
                frontend={"profile": "plain", "defines": [], "include_dirs": []},
                baseline={
                    "status": "published_benchmark_instance",
                    "tools": ["NeuralMC", "nuXmv"],
                    "source": row["experiment_driver"],
                },
                extra_files={"bind.sv": bind},
            )
        )
    if len(cases) != 219:
        raise ValueError(f"expected 219 NeuralMC cases, found {len(cases)}")
    return cases


def bedrock_label(path: Path) -> str:
    rel = path.relative_to(ROOT / "bedrock-rtl/upstream")
    return f"//{rel.parent.as_posix()}:{rel.name}"


def run_bazel_query(bazel: str, output_root: Path, expression: str, output: str) -> str:
    command = [
        bazel,
        f"--output_user_root={output_root}",
        "query",
        expression,
        f"--output={output}",
        "--noshow_progress",
    ]
    result = subprocess.run(
        command,
        cwd=ROOT / "bedrock-rtl/upstream",
        check=True,
        capture_output=True,
        text=True,
    )
    return result.stdout


def parse_bazel_rule(rule: ET.Element) -> dict[str, Any]:
    values: dict[str, Any] = {"label": rule.attrib["name"]}
    for child in rule:
        name = child.attrib.get("name")
        if not name or name == "name":
            continue
        if child.tag in {"string", "label", "boolean", "int"}:
            values[name] = child.attrib.get("value", "")
        elif child.tag == "list":
            values[name] = [item.attrib.get("value", "") for item in child]
        elif child.tag == "dict":
            values[name] = {
                pair[0].attrib.get("value", ""): pair[1].attrib.get("value", "")
                for pair in child
            }
    return values


def refresh_bedrock_cache(bazel: str, output_root: Path) -> dict[str, Any]:
    bedrock_root = ROOT / "bedrock-rtl/upstream"
    declarations_by_file: dict[str, list[dict[str, Any]]] = {}
    for path in sorted(bedrock_root.rglob("*.sv")):
        declarations = extract_macro_declarations(path, r"BR_(?:ASSERT|ASSUME)[A-Za-z0-9_]*")
        targets = [
            declaration
            for declaration in declarations
            if declaration["role"] == "assert" and declaration["form"] != "other"
        ]
        if targets:
            declarations_by_file[relative(path)] = targets
    target_count = sum(len(targets) for targets in declarations_by_file.values())
    if len(declarations_by_file) != 19 or target_count != 32:
        raise ValueError(
            "unexpected active BedRock target inventory: "
            f"{len(declarations_by_file)} files, {target_count} declarations"
        )

    labels = [bedrock_label(ROOT / path) for path in declarations_by_file]
    expression = (
        'kind("rule_verilog_fpv_test", rdeps(//..., set('
        + " ".join(labels)
        + ")))"
    )
    xml_text = run_bazel_query(bazel, output_root, expression, "xml")
    rules = {
        parsed["label"]: parsed
        for parsed in (parse_bazel_rule(rule) for rule in ET.fromstring(xml_text))
    }
    monitor_targets: dict[str, list[str]] = {}
    for source_file in sorted(declarations_by_file):
        label = bedrock_label(ROOT / source_file)
        monitor_expression = (
            f'kind("rule_verilog_fpv_test", rdeps(//..., {label}))'
        )
        monitor_targets[source_file] = sorted(
            line
            for line in run_bazel_query(
                bazel, output_root, monitor_expression, "label"
            ).splitlines()
            if line
        )
        missing = set(monitor_targets[source_file]) - set(rules)
        if missing:
            raise ValueError(f"BedRock cache is missing queried rules: {sorted(missing)[:3]}")

    cache = {
        "format_version": 1,
        "upstream_commit": locked_commit(bedrock_root),
        "active_target_files": len(declarations_by_file),
        "active_target_declarations": target_count,
        "rules": rules,
        "monitor_targets": monitor_targets,
    }
    MANIFESTS.mkdir(parents=True, exist_ok=True)
    with BEDROCK_CACHE.open("w", encoding="utf-8") as stream:
        json.dump(cache, stream, indent=2, sort_keys=True)
        stream.write("\n")
    return cache


def bedrock_config_key(rule: dict[str, Any]) -> tuple[str, str]:
    package = rule["label"].split(":", 1)[0]
    identity = {
        "package": package,
        "generator_name": rule.get("generator_name", ""),
        "top": rule.get("top", ""),
        "params": rule.get("params", {}),
        "elab_opts": rule.get("elab_opts", []),
        "defines": rule.get("defines", []),
    }
    canonical = json.dumps(identity, sort_keys=True, separators=(",", ":"))
    return canonical, hashlib.sha256(canonical.encode()).hexdigest()[:12]


def build_bedrock_cases(cache: dict[str, Any]) -> list[dict[str, Any]]:
    upstream = ROOT / "bedrock-rtl/upstream"
    if cache["upstream_commit"] != locked_commit(upstream):
        raise ValueError("BedRock formal configuration cache is stale")
    rules: dict[str, dict[str, Any]] = cache["rules"]
    cases: list[dict[str, Any]] = []

    for source_file, target_labels in sorted(cache["monitor_targets"].items()):
        path = ROOT / source_file
        declarations = extract_macro_declarations(path, r"BR_(?:ASSERT|ASSUME)[A-Za-z0-9_]*")
        target_declarations = [
            declaration
            for declaration in declarations
            if declaration["role"] == "assert" and declaration["form"] != "other"
        ]
        targets_by_label: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for declaration in target_declarations:
            targets_by_label[declaration["label"]].append(declaration)
        assumptions = assumption_refs(declarations)
        grouped: dict[str, dict[str, Any]] = {}
        for rule_label in target_labels:
            rule = rules[rule_label]
            canonical, digest = bedrock_config_key(rule)
            group = grouped.setdefault(
                canonical,
                {
                    "digest": digest,
                    "package": rule_label.split(":", 1)[0],
                    "generator_name": rule.get("generator_name", ""),
                    "top": rule.get("top", ""),
                    "parameters": rule.get("params", {}),
                    "elaboration_options": rule.get("elab_opts", []),
                    "defines": rule.get("defines", []),
                    "backends": [],
                },
            )
            group["backends"].append(
                {
                    "tool": rule.get("tool", "unknown"),
                    "bazel_target": rule_label,
                    "custom_tcl_body": rule.get("custom_tcl_body", ""),
                }
            )
        for group in grouped.values():
            group["backends"].sort(key=lambda item: (item["tool"], item["bazel_target"]))
            for target_label, variants in sorted(targets_by_label.items()):
                target = variants[0]
                semantic_key = (
                    f"bedrock-rtl:{source_file}:{target_label}:"
                    f"{group['package']}:{group['generator_name']}:{group['digest']}"
                )
                source_variants = [
                    {
                        "source_line": variant["source_line"],
                        "form": variant["form"],
                        "text": variant["text"],
                    }
                    for variant in variants
                ]
                cases.append(
                    base_case(
                        semantic_key=semantic_key,
                        suite="bedrock-rtl",
                        design=group["generator_name"] or group["top"],
                        top=group["top"],
                        target={
                            "role": "assert",
                            "label": target_label,
                            "language": "SVA",
                            "form": target["form"],
                            "source_file": source_file,
                            "source_line": target["source_line"],
                            "text": target["text"],
                            "selection_scope": "source declaration; all elaborated instances",
                            "source_variants": source_variants,
                        },
                        assumptions=assumptions,
                        files=[source_file],
                        configuration={
                            "kind": "bedrock_bazel_formal_target",
                            "configuration_digest": group["digest"],
                            "package": group["package"],
                            "generator_name": group["generator_name"],
                            "parameters": group["parameters"],
                            "elaboration_options": group["elaboration_options"],
                            "defines": group["defines"],
                        },
                        build={
                            "kind": "bazel",
                            "backend_targets": group["backends"],
                            "dependency_closure": "resolved by the upstream Bazel target",
                        },
                        frontend={
                            "profile": "bedrock",
                            "defines": ["BR_ASSERT_ON", "BR_ENABLE_FPV"],
                            "include_dirs": [],
                        },
                        baseline={
                            "status": "upstream_formal_target_configured",
                            "tools": sorted({item["tool"] for item in group["backends"]}),
                            "source": f"bedrock-rtl/upstream/{group['package'][2:]}/BUILD.bazel",
                        },
                        notes=[
                            "JG and VC Formal variants with identical elaboration are one case.",
                            "The Bazel target owns the complete RTL and assumption closure.",
                            *(
                                [
                                    "Mutually exclusive generate branches reuse this assertion label; "
                                    "all declaration sites are recorded in target.source_variants."
                                ]
                                if len(variants) > 1
                                else []
                            ),
                        ],
                    )
                )
    expected_files = int(cache["active_target_files"])
    if expected_files != 19 or not cases:
        raise ValueError("unexpected BedRock generated case inventory")
    return cases


def numeric_parameter(value: str) -> int | None:
    try:
        return int(value, 0)
    except ValueError:
        return None


def structural_parameter(name: str) -> bool:
    compact = re.sub(r"[^a-z0-9]", "", name.lower())
    if "depth" in compact:
        return True
    if not compact.startswith("num"):
        return False
    return any(
        token in compact
        for token in (
            "requester",
            "flow",
            "vc",
            "port",
            "fifo",
            "entr",
            "channel",
            "lane",
            "downstream",
            "upstream",
        )
    )


def bedrock_family_key(case: dict[str, Any]) -> tuple[str, ...]:
    configuration = case["configuration"]
    target = case["target"]
    return (
        configuration["package"],
        configuration["generator_name"],
        case["top"],
        target["source_file"],
        target["label"],
    )


def representative_score(
    candidate: dict[str, Any], candidates: list[dict[str, Any]]
) -> tuple[int, float, float, str]:
    parameter_sets = [item["configuration"]["parameters"] for item in candidates]
    candidate_parameters = candidate["configuration"]["parameters"]
    parameter_names = sorted({name for params in parameter_sets for name in params})
    degenerate = 0
    distance = 0.0
    complexity = 0.0

    for name in parameter_names:
        values = [params.get(name) for params in parameter_sets]
        candidate_value = candidate_parameters.get(name)
        if any(value is None for value in values):
            # An omitted override preserves the upstream default.
            distance += 0.0 if candidate_value is None else 1.0
            complexity += 0.0 if candidate_value is None else 1.0
            continue

        strings = [str(value) for value in values]
        numbers = [numeric_parameter(value) for value in strings]
        if all(number is not None for number in numbers):
            ordered = sorted(set(int(number) for number in numbers if number is not None))
            target_index = (len(ordered) - 1) // 2
            target_value = ordered[target_index]
            if structural_parameter(name) and target_value <= 1:
                nondegenerate = [value for value in ordered if value > 1]
                if nondegenerate:
                    target_value = nondegenerate[0]
            number = numeric_parameter(str(candidate_value))
            assert number is not None
            rank = ordered.index(number)
            target_rank = ordered.index(target_value)
            denominator = max(1, len(ordered) - 1)
            distance += abs(rank - target_rank) / denominator
            complexity += rank / denominator
            if structural_parameter(name) and number <= 1 and any(
                value > 1 for value in ordered
            ):
                degenerate += 1
            continue

        frequencies = defaultdict(int)
        for value in strings:
            frequencies[value] += 1
        preferred = min(
            frequencies,
            key=lambda value: (-frequencies[value], value),
        )
        distance += 0.0 if str(candidate_value) == preferred else 1.0
        complexity += 0.0 if str(candidate_value) == preferred else 1.0

    canonical = json.dumps(
        {
            "parameters": candidate_parameters,
            "elaboration_options": candidate["configuration"]["elaboration_options"],
            "defines": candidate["configuration"]["defines"],
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    return degenerate, round(distance, 12), round(complexity, 12), canonical


def select_bedrock_cases(
    full_cases: list[dict[str, Any]], cache: dict[str, Any]
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    families: dict[tuple[str, ...], list[dict[str, Any]]] = defaultdict(list)
    for case in full_cases:
        families[bedrock_family_key(case)].append(case)

    selected: list[dict[str, Any]] = []
    for family_key, candidates in sorted(families.items()):
        representative = min(
            candidates,
            key=lambda candidate: representative_score(candidate, candidates),
        )
        score = representative_score(representative, candidates)
        representative["configuration"]["selection"] = {
            "policy": BEDROCK_SELECTION_POLICY,
            "candidate_configurations": len(candidates),
            "property_family": {
                "package": family_key[0],
                "generator_name": family_key[1],
                "top": family_key[2],
                "source_file": family_key[3],
                "target_label": family_key[4],
            },
            "score": {
                "degenerate_dimensions": score[0],
                "distance_from_lower_medoid": score[1],
                "complexity_tiebreak": score[2],
            },
        }
        representative["notes"].append(
            "Selected as the representative configuration for this BedRock design/property family."
        )
        selected.append(representative)

    summary = {
        "selection_policy": BEDROCK_SELECTION_POLICY,
        "source_target_declarations": int(cache["active_target_declarations"]),
        "source_target_labels": len(
            {
                (case["target"]["source_file"], case["target"]["label"])
                for case in full_cases
            }
        ),
        "property_families": len(families),
        "selected_cases": len(selected),
        "full_matrix_cases": len(full_cases),
        "formal_configurations_in_full_matrix": len(
            {
                (
                    case["configuration"]["package"],
                    case["configuration"]["generator_name"],
                    case["configuration"]["configuration_digest"],
                )
                for case in full_cases
            }
        ),
        "backend_targets_before_merge": len(
            {
                backend["bazel_target"]
                for case in full_cases
                for backend in case["build"]["backend_targets"]
            }
        ),
    }
    if len(families) != 130 or len(selected) != 130 or len(full_cases) != 3711:
        raise ValueError(
            "unexpected BedRock representative selection: "
            f"{len(families)} families, {len(selected)} selected, "
            f"{len(full_cases)} full-matrix cases"
        )
    return selected, summary


def normalized_ptw_text() -> str:
    source = ROOT / "autosva/upstream/ft_ptw/sva/ptw_prop.sv"
    lines = source.read_text(encoding="utf-8").splitlines(keepends=True)
    if lines[64].strip() != "/*" or lines[256].strip() != "*/":
        raise ValueError("AutoSVA PTW comment boundaries changed upstream")
    lines[64] = "// Vigil normalization: activate the generated AutoSVA monitor.\n"
    lines[256] = "// End of the activated generated AutoSVA monitor.\n"
    return "".join(lines).replace("0'b0", "1'b0")


def ensure_normalized_ptw() -> Path:
    destination = ROOT / "autosva/normalized/ft_ptw/ptw_prop.sv"
    destination.parent.mkdir(parents=True, exist_ok=True)
    expected = normalized_ptw_text()
    if not destination.exists() or destination.read_text(encoding="utf-8") != expected:
        destination.write_text(expected, encoding="utf-8")
    return destination


def autosva_bind(design: str, assert_inputs: int) -> str:
    parameters = {
        "fifo": [".INFLIGHT_IDX (INFLIGHT_IDX)", ".SIZE (SIZE)"],
        "mmu": [
            ".INSTR_TLB_ENTRIES (INSTR_TLB_ENTRIES)",
            ".DATA_TLB_ENTRIES (DATA_TLB_ENTRIES)",
            ".ASID_WIDTH (ASID_WIDTH)",
        ],
        "ptw": [],
        "tlb": [],
    }[design]
    parameters.append(f".ASSERT_INPUTS ({assert_inputs})")
    joined = ",\n    ".join(parameters)
    return (
        "// Generated by tools/build_cases.py.\n"
        f"bind {design} {design}_prop #(\n    {joined}\n"
        f") u_vigil_{design}_sva (.*);\n"
    )


def build_autosva_cases() -> list[dict[str, Any]]:
    ptw = ensure_normalized_ptw()
    files = {
        "fifo": ROOT / "autosva/upstream/ft_fifo/sva/fifo_prop.sv",
        "mmu": ROOT / "autosva/upstream/ft_mmu/sva/mmu_prop.sv",
        "ptw": ptw,
        "tlb": ROOT / "autosva/upstream/ft_tlb/sva/tlb_prop.sv",
    }
    rtl = {
        "fifo": "autosva/upstream/quickstart/fifo.v",
        "mmu": "autosva-cva6/upstream/src/mmu.sv",
        "ptw": "autosva-cva6/upstream/src/ptw.sv",
        "tlb": "autosva-cva6/upstream/src/tlb.sv",
    }
    input_assertions = {"as__fifo_fairness", "as__ptw_req2", "as__update2"}
    cases: list[dict[str, Any]] = []
    for design, path in files.items():
        declarations = extract_native_declarations(path)
        targets = [
            declaration
            for declaration in declarations
            if declaration["role"] == "assert" and declaration["form"] != "other"
        ]
        assumptions = assumption_refs(declarations)
        for target in targets:
            assert_inputs = int(target["label"] in input_assertions)
            cases.append(
                base_case(
                    semantic_key=f"autosva:{design}:{target['label']}",
                    suite="autosva",
                    design=design,
                    top=design,
                    target={
                        "role": "assert",
                        "label": target["label"],
                        "language": "SVA",
                        "form": target["form"],
                        "source_file": target["source_file"],
                        "source_line": target["source_line"],
                        "text": target["text"],
                    },
                    assumptions=assumptions,
                    files=[rtl[design], relative(path), "@CASE_DIR@/bind.sv"],
                    configuration={
                        "kind": "autosva_generated_monitor",
                        "parameters": {"ASSERT_INPUTS": assert_inputs},
                    },
                    build={
                        "kind": "source_files",
                        "upstream_files_vc": f"autosva/upstream/ft_{design}/files.vc",
                        "comparison_tools": ["JasperGold"],
                    },
                    frontend={"profile": "plain", "defines": [], "include_dirs": []},
                    baseline={
                        "status": "paper_suite_level_only",
                        "tools": ["JasperGold"],
                        "source": "https://arxiv.org/abs/2104.04003",
                    },
                    notes=(
                        [
                            "PTW generated monitor was activated from the upstream block comment.",
                            "The invalid 0'b0 literal was normalized to 1'b0 for IEEE parsing.",
                        ]
                        if design == "ptw"
                        else []
                    ),
                    extra_files={"bind.sv": autosva_bind(design, assert_inputs)},
                )
            )
    if len(cases) != 13:
        raise ValueError(f"expected 13 active AutoSVA targets, found {len(cases)}")
    return cases


def build_symbiyosys_cases() -> list[dict[str, Any]]:
    fib = ROOT / "symbiyosys/upstream/docs/examples/demos/fib.sv"
    fib_text = fib.read_text(encoding="utf-8")
    fib_target_text = "assert property (s_eventually done);"
    fib_target_line = next(
        index
        for index, line in enumerate(fib_text.splitlines(), start=1)
        if fib_target_text in line
    )
    fib_assume_text = "assume property (s_eventually !pause);"
    fib_assume_line = next(
        index
        for index, line in enumerate(fib_text.splitlines(), start=1)
        if fib_assume_text in line
    )
    fib_case = base_case(
        semantic_key="symbiyosys:fib:eventually-done",
        suite="symbiyosys",
        design="fib",
        top="fib",
        target={
            "role": "assert",
            "label": "eventually_done_A",
            "language": "SVA",
            "form": "s_eventually",
            "source_file": relative(fib),
            "source_line": fib_target_line,
            "text": fib_target_text,
        },
        assumptions=[
            {
                "label": "eventually_unpaused_M",
                "source_file": relative(fib),
                "source_line": fib_assume_line,
                "form": "s_eventually",
            }
        ],
        files=[relative(fib)],
        configuration={"kind": "sby_task", "parameters": {}, "task": "live"},
        build={
            "kind": "symbiyosys",
            "sby_file": "symbiyosys/upstream/docs/examples/demos/fib.sby",
            "task": "live",
            "engine": "aiger suprove",
        },
        frontend={"profile": "plain", "defines": ["FORMAL"], "include_dirs": []},
        baseline={
            "status": "official_example",
            "tools": ["SymbiYosys", "sprove"],
            "source": "symbiyosys/upstream/docs/examples/demos/fib.sby",
        },
    )

    sby = ROOT / "symbiyosys/upstream/tests/regression/aiger_options.sby"
    sby_text = sby.read_text(encoding="utf-8")
    marker = "[file top.sv]\n"
    if marker not in sby_text:
        raise ValueError("missing embedded top.sv in aiger_options.sby")
    top_text = sby_text.split(marker, 1)[1]
    target_text = "assert property (s_eventually counter == 15);"
    target_line = next(
        index
        for index, line in enumerate(sby_text.splitlines(), start=1)
        if target_text in line
    )
    aiger_case = base_case(
        semantic_key="symbiyosys:aiger-options:eventually-counter-15",
        suite="symbiyosys",
        design="aiger_options",
        top="top",
        target={
            "role": "assert",
            "label": "eventually_counter_15_A",
            "language": "SVA",
            "form": "s_eventually",
            "source_file": relative(sby),
            "source_line": target_line,
            "text": target_text,
        },
        assumptions=[],
        files=["@CASE_DIR@/top.sv"],
        configuration={"kind": "sby_task", "parameters": {}, "task": "suprove_live"},
        build={
            "kind": "symbiyosys",
            "sby_file": relative(sby),
            "task": "suprove_live",
            "engine": "aiger suprove",
        },
        frontend={"profile": "plain", "defines": [], "include_dirs": []},
        baseline={
            "status": "expected_fail",
            "tools": ["SymbiYosys", "sprove"],
            "source": relative(sby),
        },
        extra_files={"top.sv": top_text},
    )
    return [fib_case, aiger_case]


def declarations_for_paths(paths: Iterable[str]) -> list[dict[str, Any]]:
    declarations: list[dict[str, Any]] = []
    for filename in paths:
        path = ROOT / filename
        if path.suffix in {".sv", ".svh", ".v"}:
            declarations.extend(extract_native_declarations(path))
    return declarations


def build_caliptra_cases() -> list[dict[str, Any]]:
    constraints = {
        "ecc-dsa-ctrl": (
            "caliptra-ecc/upstream/src/ecc/formal/properties/"
            "fv_dsa_ctrl_constraints.sv"
        ),
        "ecc-pm-ctrl": "",
        "ecc-hmac-drbg-interface": (
            "caliptra-ecc/upstream/src/ecc/formal/properties/"
            "fv_ecc_hmac_drbg_interface_constraints.sv"
        ),
    }
    compile_manifest = "caliptra-ecc/upstream/src/ecc/config/compile.yml"
    cases: list[dict[str, Any]] = []
    declaration_cache: dict[str, list[dict[str, Any]]] = {}
    for row in read_csv("caliptra-ecc.csv"):
        property_file = row["property_file"]
        declarations = declaration_cache.setdefault(
            property_file, extract_native_declarations(ROOT / property_file)
        )
        target = find_declaration(declarations, row["property_label"])
        input_files = [row["rtl_file"], property_file]
        constraint = constraints[row["design"]]
        if constraint:
            input_files.append(constraint)
        assumptions = assumption_refs(declarations_for_paths(input_files[1:]))
        cases.append(
            base_case(
                semantic_key=row["case_id"],
                suite="caliptra-ecc",
                design=row["design"],
                top=row["top"],
                target={
                    "role": "assert",
                    "label": target["label"],
                    "language": "SVA",
                    "form": row["property_form"],
                    "source_file": property_file,
                    "source_line": target["source_line"],
                    "text": target["text"],
                },
                assumptions=assumptions,
                files=input_files,
                configuration={"kind": "source_defaults", "parameters": {}},
                build={
                    "kind": "caliptra_compile_manifest",
                    "compile_manifest": compile_manifest,
                    "comparison_tools": [row["baseline_tool"]],
                },
                frontend={
                    "profile": "plain",
                    "defines": [],
                    "include_dirs": [],
                    "files": input_files[1:],
                    "scope": "property and constraint syntax; compile.yml owns RTL closure",
                },
                baseline={
                    "status": row["baseline_status"],
                    "tools": [row["baseline_tool"]],
                    "source": row["baseline_source"],
                },
                notes=[row["notes"]] if row["notes"] else [],
            )
        )
    if len(cases) != 26:
        raise ValueError(f"expected 26 Caliptra cases, found {len(cases)}")
    return cases


def build_opentitan_cases() -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []
    declaration_cache: dict[str, list[dict[str, Any]]] = {}
    for row in read_csv("opentitan-fpv.csv"):
        if row["property_role"] != "assert":
            continue
        path = ROOT / row["property_file"]
        declarations = declaration_cache.get(row["property_file"])
        if declarations is None:
            declarations = extract_macro_declarations(
                path, r"(?:ASSERT|ASSUME)(?:_[A-Za-z0-9_]+)?"
            )
            declarations.extend(extract_native_declarations(path))
            declaration_cache[row["property_file"]] = declarations
        target = find_declaration(declarations, row["property_label"])
        cases.append(
            base_case(
                semantic_key=row["case_id"],
                suite="opentitan-fpv",
                design=row["design"],
                top=row["top"],
                target={
                    "role": "assert",
                    "label": target["label"],
                    "language": "SVA",
                    "form": row["property_form"],
                    "source_file": row["property_file"],
                    "source_line": target["source_line"],
                    "text": target["text"],
                },
                assumptions=assumption_refs(declarations),
                files=[row["property_file"]],
                configuration={"kind": "fusesoc_core_defaults", "parameters": {}},
                build={
                    "kind": "fusesoc_core",
                    "core_file": row["core_file"],
                    "comparison_tools": ["JasperGold", "VC Formal"],
                },
                frontend={
                    "profile": "opentitan",
                    "defines": [],
                    "include_dirs": ["opentitan-fpv/upstream/hw/ip/prim/rtl"],
                },
                baseline={
                    "status": row["baseline_status"],
                    "tools": ["JasperGold", "VC Formal"],
                    "source": row["baseline_source"],
                },
                notes=[row["notes"]] if row["notes"] else [],
            )
        )
    if len(cases) != 20:
        raise ValueError(f"expected 20 OpenTitan assertion cases, found {len(cases)}")
    return cases


def build_avr_cases() -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []
    declaration_cache: dict[str, list[dict[str, Any]]] = {}
    for row in read_csv("avr-liveness.csv"):
        declarations = declaration_cache.setdefault(
            row["property_file"],
            extract_native_declarations(ROOT / row["property_file"]),
        )
        target = find_declaration(declarations, row["property_label"])
        parse_files = json.loads(row["parse_files"])
        cases.append(
            base_case(
                semantic_key=row["case_id"],
                suite="avr-liveness",
                design=row["design"],
                top=row["top"],
                target={
                    "role": "assert",
                    "label": target["label"],
                    "language": "SVA",
                    "form": row["property_form"],
                    "source_file": row["property_file"],
                    "source_line": target["source_line"],
                    "text": target["text"],
                },
                assumptions=assumption_refs(declarations),
                files=parse_files,
                configuration={"kind": "normalized_source", "parameters": {}},
                build={
                    "kind": "source_files",
                    "upstream_source": row["rtl_file"],
                    "comparison_tools": [row["baseline_tool"]],
                },
                frontend={"profile": "plain", "defines": [], "include_dirs": []},
                baseline={
                    "status": row["baseline_status"],
                    "tools": [row["baseline_tool"]],
                    "source": row["baseline_source"],
                },
                notes=[row["notes"]] if row["notes"] else [],
            )
        )
    if len(cases) != 10:
        raise ValueError(f"expected 10 AVR cases, found {len(cases)}")
    return cases


def load_id_map() -> dict[str, str]:
    path = CASES / "id-map.json"
    if not path.exists():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("selection_policy") != ID_MAP_POLICY:
        return {}
    return {str(key): str(value) for key, value in data["semantic_keys"].items()}


def assign_ids(cases: list[dict[str, Any]]) -> dict[str, str]:
    id_map = load_id_map()
    used = {
        int(case_id.split("-", 1)[1])
        for case_id in id_map.values()
        if CASE_ID_PATTERN.fullmatch(case_id)
    }
    next_id = max(used, default=0) + 1
    for case in sorted(
        cases,
        key=lambda item: (SUITE_ORDER[item["suite"]], item["semantic_key"]),
    ):
        key = case["semantic_key"]
        if key not in id_map:
            while next_id in used:
                next_id += 1
            id_map[key] = f"LIV-{next_id:06d}"
            used.add(next_id)
            next_id += 1
        case["case_id"] = id_map[key]
    active_ids = [case["case_id"] for case in cases]
    if len(active_ids) != len(set(active_ids)):
        raise ValueError("duplicate active case IDs")
    return id_map


def resolved_files(case: dict[str, Any], case_id: str) -> list[str]:
    case_dir = f"cases/{case_id}"
    return [filename.replace("@CASE_DIR@", case_dir) for filename in case["inputs"]["files"]]


def write_bedrock_selection(cases: list[dict[str, Any]]) -> None:
    fields = [
        "case_id",
        "property_family_id",
        "package",
        "generator_name",
        "top",
        "property_file",
        "property_label",
        "candidate_configurations",
        "selected_configuration_digest",
        "parameters_json",
        "backend_targets",
    ]
    rows: list[dict[str, Any]] = []
    for case in sorted(
        (item for item in cases if item["suite"] == "bedrock-rtl"),
        key=bedrock_family_key,
    ):
        configuration = case["configuration"]
        family = configuration["selection"]["property_family"]
        family_key = json.dumps(family, sort_keys=True, separators=(",", ":"))
        rows.append(
            {
                "case_id": case["case_id"],
                "property_family_id": "BRF-"
                + hashlib.sha256(family_key.encode()).hexdigest()[:10],
                "package": family["package"],
                "generator_name": family["generator_name"],
                "top": family["top"],
                "property_file": family["source_file"],
                "property_label": family["target_label"],
                "candidate_configurations": configuration["selection"][
                    "candidate_configurations"
                ],
                "selected_configuration_digest": configuration[
                    "configuration_digest"
                ],
                "parameters_json": json.dumps(
                    configuration["parameters"], sort_keys=True
                ),
                "backend_targets": ";".join(
                    backend["bazel_target"]
                    for backend in case["build"]["backend_targets"]
                ),
            }
        )
    with (MANIFESTS / "bedrock-selection.csv").open(
        "w", newline="", encoding="utf-8"
    ) as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def write_cases(
    cases: list[dict[str, Any]],
    id_map: dict[str, str],
    bedrock_summary: dict[str, Any],
) -> None:
    CASES.mkdir(parents=True, exist_ok=True)
    active_ids = {case["case_id"] for case in cases}
    for path in CASES.iterdir():
        if path.is_dir() and CASE_ID_PATTERN.fullmatch(path.name) and path.name not in active_ids:
            shutil.rmtree(path)

    rows: list[dict[str, Any]] = []
    for case in sorted(cases, key=lambda item: item["case_id"]):
        case_id = case["case_id"]
        case_dir = CASES / case_id
        case_dir.mkdir(parents=True, exist_ok=True)
        extra_files = case.pop("_extra_files")
        for stale in case_dir.iterdir():
            if stale.is_file():
                stale.unlink()
        for filename, content in sorted(extra_files.items()):
            (case_dir / filename).write_text(content, encoding="utf-8")

        case["inputs"]["files"] = resolved_files(case, case_id)
        target = case["target"]
        with (case_dir / "case.json").open("w", encoding="utf-8") as stream:
            json.dump(case, stream, indent=2, sort_keys=True)
            stream.write("\n")

        rows.append(
            {
                "case_id": case_id,
                "semantic_key": case["semantic_key"],
                "suite": case["suite"],
                "design": case["design"],
                "top": case["top"],
                "target_label": target["label"],
                "target_language": target["language"],
                "target_form": target["form"],
                "property_file": target["source_file"],
                "property_line": target["source_line"],
                "parameters_json": json.dumps(
                    case["configuration"].get("parameters", {}), sort_keys=True
                ),
                "assumption_count": len(case["assumptions"]),
                "baseline_status": case["baseline"]["status"],
                "baseline_tools": ";".join(case["baseline"]["tools"]),
                "case_dir": f"cases/{case_id}",
            }
        )

    with (CASES / "index.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=INDEX_FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    with (CASES / "id-map.json").open("w", encoding="utf-8") as stream:
        json.dump(
            {
                "format_version": 2,
                "selection_policy": ID_MAP_POLICY,
                "semantic_keys": id_map,
            },
            stream,
            indent=2,
            sort_keys=True,
        )
        stream.write("\n")

    counts: dict[str, int] = defaultdict(int)
    for case in cases:
        counts[case["suite"]] += 1
    stats = {
        "format_version": 1,
        "definition": "one fixed configuration and one assertion target",
        "total_cases": len(cases),
        "suites": dict(sorted(counts.items(), key=lambda item: SUITE_ORDER[item[0]])),
        "assumptions_are_cases": False,
        "tool_backend_variants_are_cases": False,
    }
    stats["bedrock_selection"] = bedrock_summary
    with (CASES / "stats.json").open("w", encoding="utf-8") as stream:
        json.dump(stats, stream, indent=2)
        stream.write("\n")
    write_bedrock_selection(cases)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--refresh-bedrock",
        action="store_true",
        help="Re-query BedRock's Bazel graph before generating cases.",
    )
    parser.add_argument(
        "--bazel",
        default=os.environ.get("BEDROCK_BAZEL", "bazel"),
        help="Bazel binary used with --refresh-bedrock.",
    )
    parser.add_argument(
        "--bazel-output-root",
        type=Path,
        default=Path(
            os.environ.get(
                "VIGIL_TMPDIR",
                os.environ.get("TMPDIR", str(Path.home() / "tmp")),
            )
        )
        / "vigil-bedrock-bazel",
        help="Temporary Bazel output root.",
    )
    args = parser.parse_args()

    if args.refresh_bedrock:
        cache = refresh_bedrock_cache(args.bazel, args.bazel_output_root)
    elif BEDROCK_CACHE.exists():
        cache = json.loads(BEDROCK_CACHE.read_text(encoding="utf-8"))
    else:
        parser.error("BedRock cache is missing; run once with --refresh-bedrock")

    full_bedrock_cases = build_bedrock_cases(cache)
    bedrock_cases, bedrock_summary = select_bedrock_cases(
        full_bedrock_cases, cache
    )
    cases = [
        *build_neuralmc_cases(),
        *bedrock_cases,
        *build_autosva_cases(),
        *build_symbiyosys_cases(),
        *build_caliptra_cases(),
        *build_opentitan_cases(),
        *build_avr_cases(),
    ]
    semantic_keys = [case["semantic_key"] for case in cases]
    if len(semantic_keys) != len(set(semantic_keys)):
        raise ValueError("duplicate semantic case keys")
    id_map = assign_ids(cases)
    write_cases(cases, id_map, bedrock_summary)
    print(f"Generated {len(cases)} one-target liveness cases in {CASES}")


if __name__ == "__main__":
    main()
