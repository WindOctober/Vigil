#!/usr/bin/env python3
"""Validate the generated one-target liveness case collection."""

from __future__ import annotations

import csv
import json
import re
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "cases"
CASE_ID_PATTERN = re.compile(r"LIV-[0-9]{6}")
FORBIDDEN_INPUT_SUFFIXES = {".aig", ".aag", ".smv"}
BEDROCK_SELECTION_POLICY = "property-family-lower-medoid-v1"


def load_index() -> list[dict[str, str]]:
    with (CASES / "index.csv").open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def check_relative_file(filename: str, case_id: str) -> Path:
    path = Path(filename)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"{case_id}: unsafe input path {filename}")
    if path.suffix.lower() in FORBIDDEN_INPUT_SUFFIXES:
        raise ValueError(f"{case_id}: lowered non-source input {filename}")
    absolute = ROOT / path
    if not absolute.is_file():
        raise FileNotFoundError(f"{case_id}: missing input {filename}")
    return absolute


def main() -> None:
    rows = load_index()
    ids = [row["case_id"] for row in rows]
    semantic_keys = [row["semantic_key"] for row in rows]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate case_id in cases/index.csv")
    if len(semantic_keys) != len(set(semantic_keys)):
        raise ValueError("duplicate semantic_key in cases/index.csv")
    if any(not CASE_ID_PATTERN.fullmatch(case_id) for case_id in ids):
        raise ValueError("invalid numbered case ID")

    directories = sorted(
        path.name
        for path in CASES.iterdir()
        if path.is_dir() and CASE_ID_PATTERN.fullmatch(path.name)
    )
    if set(ids) != set(directories):
        raise ValueError("case directories and index rows differ")

    id_map_data = json.loads((CASES / "id-map.json").read_text(encoding="utf-8"))
    id_map = id_map_data["semantic_keys"]
    stats = json.loads((CASES / "stats.json").read_text(encoding="utf-8"))
    suite_counts: Counter[str] = Counter()
    bedrock_families: set[tuple[str, ...]] = set()
    bedrock_cases: dict[str, dict[str, object]] = {}

    for row in rows:
        case_id = row["case_id"]
        case_dir = CASES / case_id
        case = json.loads((case_dir / "case.json").read_text(encoding="utf-8"))
        if case["case_id"] != case_id:
            raise ValueError(f"{case_id}: case.json ID mismatch")
        if case["semantic_key"] != row["semantic_key"]:
            raise ValueError(f"{case_id}: semantic key mismatch")
        if id_map.get(case["semantic_key"]) != case_id:
            raise ValueError(f"{case_id}: id-map mismatch")
        if case["suite"] != row["suite"]:
            raise ValueError(f"{case_id}: suite mismatch")
        if case["schema_version"] != 1:
            raise ValueError(f"{case_id}: unsupported schema version")

        target = case.get("target")
        if not isinstance(target, dict) or target.get("role") != "assert":
            raise ValueError(f"{case_id}: case must contain exactly one assert target")
        required_target = {
            "label",
            "language",
            "form",
            "source_file",
            "source_line",
            "text",
        }
        if not required_target.issubset(target):
            raise ValueError(f"{case_id}: incomplete target metadata")
        if row["target_label"] != target["label"]:
            raise ValueError(f"{case_id}: target label differs from index")
        if row["property_file"] != target["source_file"]:
            raise ValueError(f"{case_id}: property source differs from index")
        if int(row["property_line"]) != int(target["source_line"]):
            raise ValueError(f"{case_id}: property line differs from index")

        property_path = check_relative_file(target["source_file"], case_id)
        source_lines = property_path.read_text(
            encoding="utf-8", errors="replace"
        ).splitlines()
        source_line = int(target["source_line"])
        if not 1 <= source_line <= len(source_lines):
            raise ValueError(f"{case_id}: target source line is out of range")

        assumptions = case.get("assumptions")
        if not isinstance(assumptions, list):
            raise ValueError(f"{case_id}: assumptions must be a list")
        if int(row["assumption_count"]) != len(assumptions):
            raise ValueError(f"{case_id}: assumption count differs from index")
        for assumption in assumptions:
            if not {"label", "source_file", "source_line", "form"}.issubset(
                assumption
            ):
                raise ValueError(f"{case_id}: incomplete assumption reference")
            check_relative_file(assumption["source_file"], case_id)

        files = case.get("inputs", {}).get("files")
        if not isinstance(files, list) or not files:
            raise ValueError(f"{case_id}: files list is empty")
        for filename in files:
            check_relative_file(filename, case_id)

        if case["suite"] == "bedrock-rtl":
            selection = case["configuration"].get("selection")
            if not isinstance(selection, dict):
                raise ValueError(f"{case_id}: missing BedRock representative selection")
            if selection.get("policy") != BEDROCK_SELECTION_POLICY:
                raise ValueError(f"{case_id}: unknown BedRock selection policy")
            family = selection.get("property_family")
            if not isinstance(family, dict):
                raise ValueError(f"{case_id}: missing BedRock property family")
            family_key = (
                str(family["package"]),
                str(family["generator_name"]),
                str(family["top"]),
                str(family["source_file"]),
                str(family["target_label"]),
            )
            if family_key in bedrock_families:
                raise ValueError(f"{case_id}: duplicate BedRock property family")
            bedrock_families.add(family_key)
            bedrock_cases[case_id] = case
        suite_counts[case["suite"]] += 1

    if stats["total_cases"] != len(rows):
        raise ValueError("stats.json total differs from index")
    if stats["suites"] != dict(suite_counts):
        raise ValueError("stats.json suite counts differ from index")
    if stats["assumptions_are_cases"] or stats["tool_backend_variants_are_cases"]:
        raise ValueError("stats.json encodes the wrong case-counting policy")
    selection_summary = stats.get("bedrock_selection", {})
    if (
        selection_summary.get("selection_policy") != BEDROCK_SELECTION_POLICY
        or selection_summary.get("property_families") != len(bedrock_families)
        or selection_summary.get("selected_cases") != len(bedrock_cases)
        or selection_summary.get("full_matrix_cases") != 3711
    ):
        raise ValueError("stats.json BedRock selection summary is inconsistent")

    selection_path = ROOT / "manifests/bedrock-selection.csv"
    with selection_path.open(newline="", encoding="utf-8") as stream:
        selection_rows = list(csv.DictReader(stream))
    if len(selection_rows) != len(bedrock_cases):
        raise ValueError("bedrock-selection.csv row count differs from selected cases")
    for selection_row in selection_rows:
        case_id = selection_row["case_id"]
        case = bedrock_cases.get(case_id)
        if case is None:
            raise ValueError(f"bedrock-selection.csv references unknown case {case_id}")
        configuration = case["configuration"]
        target = case["target"]
        if (
            selection_row["selected_configuration_digest"]
            != configuration["configuration_digest"]
            or selection_row["property_label"] != target["label"]
            or selection_row["property_file"] != target["source_file"]
        ):
            raise ValueError(f"{case_id}: BedRock selection manifest mismatch")

    print(f"PASS: {len(rows)} case directories match cases/index.csv")
    for suite, count in suite_counts.items():
        print(f"  {suite}: {count}")


if __name__ == "__main__":
    main()
