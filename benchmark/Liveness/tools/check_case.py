#!/usr/bin/env python3
"""Inspect or run the Slang frontend on one numbered liveness case."""

from __future__ import annotations

import argparse
import csv
import json
import shlex
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "cases/index.csv"
SLANG = ROOT.parent.parent / "tools/slang-v11.0/bin/slang"


def load_index() -> list[dict[str, str]]:
    with MANIFEST.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def select_case(rows: list[dict[str, str]], selector: str) -> dict[str, str]:
    exact = [
        row
        for row in rows
        if row["case_id"] == selector or row["semantic_key"] == selector
    ]
    if exact:
        return exact[0]
    suffix = [
        row
        for row in rows
        if row["semantic_key"].endswith(selector)
        or row["target_label"] == selector
    ]
    if len(suffix) == 1:
        return suffix[0]
    if len(suffix) > 1:
        choices = "\n  ".join(
            f"{row['case_id']}  {row['semantic_key']}" for row in suffix[:30]
        )
        remainder = "" if len(suffix) <= 30 else f"\n  ... {len(suffix) - 30} more"
        raise SystemExit(f"ambiguous case selector {selector!r}:\n  {choices}{remainder}")
    raise SystemExit(f"unknown case: {selector}")


def slang_command(case: dict[str, object]) -> list[str]:
    frontend = case["frontend"]
    assert isinstance(frontend, dict)
    files = case["inputs"]
    assert isinstance(files, dict)
    command = [str(SLANG), "--std", "1800-2023", "--parse-only"]
    profile = frontend.get("profile", "plain")
    if profile in {"bedrock", "opentitan"}:
        command.extend(["--compat", "vcs"])
    for define in frontend.get("defines", []):
        command.append(f"-D{define}")
    include_dirs = list(frontend.get("include_dirs", []))
    if profile == "bedrock":
        include_dirs.extend(
            sorted(
                {
                    relative.parent.relative_to(ROOT).as_posix()
                    for relative in (ROOT / "bedrock-rtl/upstream").rglob("*.svh")
                }
            )
        )
    for include_dir in include_dirs:
        command.append(f"-I{include_dir}")
    frontend_files = frontend.get("files", files["files"])
    command.extend(str(filename) for filename in frontend_files)
    return command


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "selector",
        nargs="?",
        help="Numbered ID, exact semantic key, unique key suffix, or unique label.",
    )
    parser.add_argument(
        "--list",
        dest="list_suite",
        nargs="?",
        const="",
        metavar="SUITE",
        help="List cases, optionally restricted to one suite.",
    )
    parser.add_argument(
        "--show",
        action="store_true",
        help="Print case.json instead of invoking Slang.",
    )
    parser.add_argument(
        "--print-command",
        action="store_true",
        help="Print the Slang command without running it.",
    )
    args = parser.parse_args()
    rows = load_index()

    if args.list_suite is not None:
        for row in rows:
            if not args.list_suite or row["suite"] == args.list_suite:
                print(
                    f"{row['case_id']}  {row['suite']:<16} "
                    f"{row['design']:<44} {row['target_label']}"
                )
        return
    if not args.selector:
        parser.error("selector is required unless --list is used")

    row = select_case(rows, args.selector)
    case_path = ROOT / row["case_dir"] / "case.json"
    case = json.loads(case_path.read_text(encoding="utf-8"))
    if args.show:
        print(json.dumps(case, indent=2, sort_keys=True))
        return
    if not SLANG.is_file():
        raise SystemExit(f"local Slang v11 is missing: {SLANG}")

    missing = [
        filename
        for filename in case["inputs"]["files"]
        if not (ROOT / filename).is_file()
    ]
    if missing:
        raise SystemExit(f"missing case input: {missing[0]}")
    command = slang_command(case)
    print(shlex.join(command))
    if args.print_command:
        return
    subprocess.run(command, cwd=ROOT, check=True)
    print(
        f"PASS {case['case_id']} {case['semantic_key']} "
        f"(target={case['target']['label']}, baseline={case['baseline']['status']})"
    )


if __name__ == "__main__":
    main()
