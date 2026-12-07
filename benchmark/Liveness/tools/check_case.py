#!/usr/bin/env python3
"""Inspect benchmark descriptors, validate inputs, or invoke the Slang frontend."""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "cases"
SLANG = (
    Path(os.environ["SLANG_ROOT"]) / "bin/slang"
    if os.environ.get("SLANG_ROOT")
    else Path(shutil.which("slang") or "slang")
)

VCS_METADATA = {".git", ".gitattributes", ".gitignore", ".gitmodules"}
GENERATED_DIRECTORIES = {"__pycache__", ".pytest_cache", ".mypy_cache"}
GENERATED_FILENAMES = {"transcript"}
GENERATED_SUFFIXES = {
    ".aag",
    ".aig",
    ".btor2",
    ".exe",
    ".pyc",
    ".smv",
    ".ucdb",
    ".wlf",
}


def allowed(relative: Path, retained: list[str]) -> bool:
    if "." in retained:
        return True
    text = relative.as_posix()
    return any(text == prefix or text.startswith(prefix.rstrip("/") + "/") for prefix in retained)


def excluded(relative: Path, prefixes: list[str], globs: list[str]) -> bool:
    text = relative.as_posix()
    if any(
        text == prefix or text.startswith(prefix.rstrip("/") + "/")
        for prefix in prefixes
    ):
        return True
    return any(relative.match(pattern) for pattern in globs)


def validate_file_hashes() -> None:
    """Check individually pinned files outside the upstream snapshot roots."""
    lock = json.loads((ROOT / "sources.lock.json").read_text(encoding="utf-8"))
    for filename, record in lock.get("files", {}).items():
        relative = Path(filename)
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"unsafe locked path: {filename}")
        path = ROOT / relative
        if not path.resolve().is_relative_to(ROOT.resolve()):
            raise ValueError(f"locked path escapes source root: {filename}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != record["sha256"]:
            raise ValueError(f"source checksum mismatch: {filename}")
        if not record.get("origin"):
            raise ValueError(f"missing source provenance: {filename}")


def validate_liveness() -> None:
    validate_file_hashes()
    source_lock = json.loads((ROOT / "sources.lock.json").read_text(encoding="utf-8"))
    snapshot = json.loads((ROOT / "snapshot.lock.json").read_text(encoding="utf-8"))
    closure = json.loads(
        (ROOT / "source-closure.lock.json").read_text(encoding="utf-8")
    )
    if set(source_lock["sources"]) != set(snapshot["suites"]):
        raise ValueError("source and snapshot lock suite sets differ")
    if not set(closure["suites"]).issubset(snapshot["suites"]):
        raise ValueError("source closure lock names an unknown suite")

    for suite, policy in sorted(snapshot["suites"].items()):
        upstream = ROOT / suite / "upstream"
        retained = [str(path) for path in policy["retained_paths"]]
        excluded_paths = [str(path) for path in policy.get("excluded_paths", [])]
        excluded_globs = [str(pattern) for pattern in policy.get("excluded_globs", [])]
        if not upstream.is_dir():
            raise FileNotFoundError(f"missing vendored source root: {upstream}")
        for required in retained:
            if required != "." and not (upstream / required).exists():
                raise FileNotFoundError(f"{suite}: missing retained path {required}")
        for path in upstream.rglob("*"):
            relative = path.relative_to(upstream)
            if any(part in VCS_METADATA for part in relative.parts):
                raise ValueError(f"{suite}: nested VCS metadata remains at {path}")
            if any(part in GENERATED_DIRECTORIES for part in relative.parts):
                raise ValueError(f"{suite}: generated cache remains at {path}")
            if excluded(relative, excluded_paths, excluded_globs):
                raise ValueError(f"{suite}: explicitly excluded content remains at {path}")
            if path.is_file() and (
                path.name in GENERATED_FILENAMES
                or path.suffix.lower() in GENERATED_SUFFIXES
            ):
                raise ValueError(f"{suite}: generated result or binary remains at {path}")
            if (path.is_file() or path.is_symlink()) and not allowed(
                relative, retained
            ):
                raise ValueError(f"{suite}: file is outside the retained snapshot: {path}")

        exact = closure["suites"].get(suite)
        if exact is not None:
            expected = set(exact["retained_files"])
            actual = {
                path.relative_to(upstream).as_posix()
                for path in upstream.rglob("*")
                if path.is_file() or path.is_symlink()
            }
            missing = sorted(expected - actual)
            extra = sorted(actual - expected)
            if missing:
                raise FileNotFoundError(
                    f"{suite}: exact source closure is missing {missing[0]}"
                )
            if extra:
                raise ValueError(
                    f"{suite}: file is outside the exact source closure: {extra[0]}"
                )


def source_path(filename: str) -> Path:
    path = Path(filename)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"unsafe source path: {filename}")
    resolved = (ROOT / path).resolve()
    if not resolved.is_relative_to(ROOT.resolve()) or not resolved.is_file():
        raise ValueError(f"missing or external source file: {filename}")
    return resolved


def strings(value: object) -> bool:
    return isinstance(value, list) and all(isinstance(item, str) for item in value)


def valid_initialization(init: object) -> bool:
    if not isinstance(init, dict):
        return False
    match init.get("kind"):
        case "source" | "symbolic":
            return set(init) == {"kind"}
        case "reset":
            return (set(init) == {"kind", "signal", "active_level"} and isinstance(init["signal"], str)
                    and type(init["active_level"]) is int and init["active_level"] in (0, 1))
        case "sequence":
            return (not set(init) - {"kind", "scope", "uninitialized", "steps"}
                    and isinstance(init.get("scope", ""), str)
                    and init.get("uninitialized", "language_default") in ("language_default", "symbolic_bits")
                    and isinstance(init.get("steps"), list) and all(
                        isinstance(step, dict) and not set(step) - {"assume", "hold"}
                        and isinstance(step.get("assume"), str) and strings(step.get("hold", []))
                        for step in init["steps"]))
        case _:
            return False


def validate_clocks(clocks: list, directory: Path) -> None:
    if not isinstance(clocks, list) or not clocks:
        raise ValueError(f"{directory.name}: invalid clocks")
    clock_names = []
    parents = {}
    for clock in clocks:
        name = clock.get("signal") if isinstance(clock, dict) else None
        if not isinstance(name, str) or not name.strip():
            raise ValueError(f"{directory.name}: invalid clock signal")
        clock_names.append(name)
        if set(clock) - {"signal", "interval", "initial_phase", "change_phase", "progress", "inputs", "rate_inputs", "rate_edges"}:
            raise ValueError(f"{directory.name}: unknown clock field")
        phase = clock.get("initial_phase")
        change = clock.get("change_phase")
        if ((change is not None and (type(change) is not int or change not in (0, 2)))
                or (phase is not None and (type(phase) is not int or not 0 <= phase < 4))
                or type(clock.get("progress", False)) is not bool):
            raise ValueError(f"{directory.name}: invalid clock schedule")
        iv = clock.get("interval")
        if iv is not None:
            if not isinstance(iv, dict) or set(iv) - {
                "reference", "min_edges", "max_edges", "reference_edges", "child_edges", "initial_gap"
            }:
                raise ValueError(f"{directory.name}: invalid clock interval fields")
            ref, lo, hi, gap = (iv.get(k) for k in ("reference", "min_edges", "max_edges", "initial_gap"))
            if (not isinstance(ref, str) or not ref.strip()
                    or type(lo) is not int or type(hi) is not int or not 1 <= lo <= hi < 2**32 - 1
                    or (gap is not None and (type(gap) is not int or not 0 <= gap <= hi))
                    or any(iv.get(k, "both_edges") not in ("posedge", "both_edges")
                           for k in ("reference_edges", "child_edges"))):
                raise ValueError(f"{directory.name}: invalid clock interval for {name}")
            parents[name] = ref
        if clock.get("rate_edges", "posedge") not in ("posedge", "both_edges"):
            raise ValueError(f"{directory.name}: invalid rate_edges")
        for field in ("inputs", "rate_inputs"):
            inputs = clock.get(field, [])
            if not isinstance(inputs, list) or any(not isinstance(i, str) or not i.strip() for i in inputs):
                raise ValueError(f"{directory.name}: invalid {field}")
    if len(set(clock_names)) != len(clock_names):
        raise ValueError(f"{directory.name}: duplicate clock input")
    for name in parents:
        seen = set()
        while name in parents:
            if name in seen:
                raise ValueError(f"{directory.name}: cycle in clock interval references")
            seen.add(name)
            name = parents[name]
        if name not in clock_names:
            raise ValueError(f"{directory.name}: unknown reference clock {name}")


def run_case(manifest: dict, directory: Path) -> dict:
    """Resolve one versioned manifest into a catalog entry."""
    if (type(manifest.get("version")) is not int or manifest["version"] != 1
            or set(manifest) - {"version", "suite", "unsupported_requirements", "design", "verify", "clock", "initialization", "reset_mode", "reset"}):
        raise ValueError(f"{directory.name}: invalid vigil.toml version or fields")
    if not isinstance(manifest.get("suite", ""), str) or not valid_initialization(manifest.get("initialization", {"kind": "source"})):
        raise ValueError(f"{directory.name}: invalid suite or initialization")
    design = manifest.get("design")
    if (not isinstance(design, dict) or set(design) - {
            "top", "files", "parameters", "include_dirs", "defines", "allow_hierarchical_const", "undriven_nets", "input_domain"}
            or not isinstance(design.get("top"), str) or not design["top"].strip()):
        raise ValueError(f"{directory.name}: invalid design")
    if not all(strings(design.get(k, [])) for k in ("files", "defines", "include_dirs")):
        raise ValueError(f"{directory.name}: expected string arrays in design")
    params = design.get("parameters", {})
    if not isinstance(params, dict) or any(
        not re.fullmatch(r"[A-Za-z0-9_]+", k) or type(v) not in (str, int) for k, v in params.items()
    ):
        raise ValueError(f"{directory.name}: invalid design.parameters")
    if not isinstance(manifest.get("verify"), dict) or set(manifest["verify"]) != {"targets"}:
        raise ValueError(f"{directory.name}: expected verify.targets")
    clocks = manifest.get("clock")
    requirements = manifest.get("unsupported_requirements", [])
    if not isinstance(requirements, list) or any(
        not isinstance(r, str) or not r.strip() for r in requirements
    ):
        raise ValueError(f"{directory.name}: invalid unsupported_requirements")
    if type(design.get("allow_hierarchical_const", False)) is not bool:
        raise ValueError(f"{directory.name}: invalid allow_hierarchical_const")
    if design.get("undriven_nets", "ieee") not in ("ieee", "symbolic"):
        raise ValueError(f"{directory.name}: invalid undriven_nets")
    if design.get("input_domain", "two_state") not in ("two_state", "four_state"):
        raise ValueError(f"{directory.name}: invalid input_domain")
    validate_clocks(clocks, directory)
    reset_mode = manifest.get("reset_mode", "locked")
    resets = manifest.get("reset", [])
    if reset_mode not in ("locked", "dynamic") or not isinstance(resets, list):
        raise ValueError(f"{directory.name}: invalid reset contract")
    levels = {}
    for r in resets:
        if (not isinstance(r, dict) or set(r) != {"signal", "active_level"}
                or not isinstance(r["signal"], str) or type(r["active_level"]) is not int
                or r["active_level"] not in (0, 1) or r["signal"] in levels):
            raise ValueError(f"{directory.name}: invalid or duplicate reset")
        levels[r["signal"]] = r["active_level"]
    init = manifest.get("initialization", {})
    if init.get("kind") == "reset" and levels.setdefault(init["signal"], init["active_level"]) != init["active_level"]:
        raise ValueError(f"{directory.name}: conflicting startup reset polarity")
    reserved = {name for c in clocks for name in [c["signal"], *c.get("rate_inputs", [])]}
    if any(not name.strip() or name in reserved for name in levels):
        raise ValueError(f"{directory.name}: reset must name a non-clock, non-rate input")
    targets = manifest["verify"]["targets"]
    if targets != "all" and (
        not isinstance(targets, list) or not targets
        or any(not isinstance(t, str) or not t for t in targets)
        or len(set(targets)) != len(targets)
    ):
        raise ValueError(f"{directory.name}: invalid targets")
    files = design.get("files")
    if not isinstance(files, list) or not files:
        raise ValueError(f"{directory.name}: empty input list")

    def resolve(filename: str, is_directory: bool = False) -> str:
        if not isinstance(filename, str) or not filename or Path(filename).is_absolute():
            raise ValueError(f"{directory.name}: expected relative input path: {filename}")
        path = (directory / filename).resolve()
        if not path.is_relative_to(ROOT.resolve()) or not (
            path.is_dir() if is_directory else path.is_file()
        ):
            raise ValueError(f"{directory.name}: missing or external input {filename}")
        return path.relative_to(ROOT.resolve()).as_posix()

    resolved = [resolve(name) for name in files]
    for filename in resolved:
        if Path(filename).suffix.lower() in {".aig", ".aag", ".smv", ".btor2"}:
            raise ValueError(f"{directory.name}: lowered representation is not a source input")
    return {
        "case_id": directory.name, "semantic_key": directory.name,
        "suite": manifest.get("suite", ""), "top": design["top"],
        "targets": targets,
        "clocks": clocks,
        "reset_mode": reset_mode,
        "resets": [{"signal": n, "active_level": v} for n, v in levels.items()],
        "undriven_nets": design.get("undriven_nets", "ieee"),
        "input_domain": design.get("input_domain", "two_state"),
        "initialization": manifest.get("initialization", {"kind": "source"}),
        "target": {"label": targets if targets == "all" else ",".join(targets)},
        "configuration": {"parameters": design.get("parameters", {})},
        "inputs": {"files": resolved}, "build": {},
        "unsupported_requirements": requirements,
        "frontend": {
            "defines": design.get("defines", []),
            "include_dirs": [resolve(p, True) for p in design.get("include_dirs", [])],
            "options": ["--allow-hierarchical-const"] if design.get("allow_hierarchical_const", False) else [],
        },
    }


def load_cases() -> list[dict]:
    cases = []
    keys = set()
    for directory in sorted(CASES.iterdir()):
        if not directory.is_dir() or not directory.name.startswith("LIV-"):
            continue
        if not re.fullmatch(r"LIV-[0-9]{6}", directory.name):
            raise ValueError(f"invalid case directory: {directory.name}")
        with (directory / "vigil.toml").open("rb") as source:
            case = run_case(tomllib.load(source), directory)
        if case["semantic_key"] in keys:
            raise ValueError(f"duplicate semantic key: {case['semantic_key']}")
        keys.add(case["semantic_key"])
        cases.append(case)
    if not cases:
        raise ValueError("no benchmark cases found")
    return cases


def select_case(cases: list[dict], selector: str) -> dict:
    exact = [c for c in cases if selector in (c["case_id"], c["semantic_key"])]
    matches = exact or [
        c for c in cases
        if c["semantic_key"].endswith(selector) or c["target"]["label"] == selector
    ]
    if len(matches) != 1:
        names = ", ".join(c["case_id"] for c in matches)
        raise ValueError(f"selector {selector!r} matched {len(matches)} cases: {names}")
    return matches[0]


def slang_command(case: dict[str, object], elaborate: bool = False) -> list[str]:
    frontend = case["frontend"]
    assert isinstance(frontend, dict)
    files = case["inputs"]
    assert isinstance(files, dict)
    command = [str(SLANG), "--std", "1800-2023"]
    if elaborate:
        command.extend(["--top", str(case["top"])])
        parameters = frontend.get(
            "top_parameters", case["configuration"].get("parameters", {})
        )
        for name, value in parameters.items():
            if isinstance(value, bool):
                value = int(value)
            command.extend(["-G", f"{name}={value}"])
    else:
        command.append("--parse-only")
    if frontend.get("single_compilation_unit", False):
        command.append("--single-unit")
    # Keep compatibility switches explicit; never let metadata turn a full
    # elaboration request into parse-only or ignore missing modules.
    for option in frontend.get("options", []):
        if option != "--allow-hierarchical-const":
            raise ValueError(f"unsupported frontend option: {option}")
        command.append(option)
    profile = frontend.get("profile", "plain")
    if profile in {"bedrock", "opentitan"}:
        command.extend(["--compat", "vcs"])
    for define in frontend.get("defines", []):
        command.append(f"-D{define}")
    for undefine in frontend.get("undefines", []):
        command.append(f"-U{undefine}")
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
    # Syntax-only projections are not a complete design closure.
    frontend_files = files["files"] if elaborate else frontend.get("files", files["files"])
    command.extend(str(filename) for filename in frontend_files)
    return command



def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selector", nargs="?", help="Case ID, semantic key, or unique target label.")
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--list", nargs="?", const="", metavar="SUITE", help="List cases, optionally by suite.")
    actions.add_argument("--stats", action="store_true", help="Compute case counts from descriptors.")
    actions.add_argument("--validate", action="store_true", help="Validate descriptors, source paths, hashes, and snapshots.")
    actions.add_argument("--show", action="store_true", help="Print the selected descriptor.")
    actions.add_argument("--print-command", action="store_true", help="Print the Slang command without executing it.")
    parser.add_argument("--elaborate", action="store_true", help="Compile the full design instead of parsing a syntax projection.")
    args = parser.parse_args()
    cases = load_cases()
    if args.validate:
        validate_liveness()
        print(f"PASS: {len(cases)} descriptors and source integrity checks; no proof run.")
        return
    if args.stats or (not args.selector and args.list is None and not (args.show or args.print_command or args.elaborate)):
        print(json.dumps({"total_cases": len(cases), "suites": dict(sorted(Counter(c["suite"] for c in cases).items()))}, indent=2))
        return
    if args.list is not None:
        for case in cases:
            if not args.list or case["suite"] == args.list:
                print(f"{case['case_id']}  {case['suite']:<16} {case['top']:<44} {case['target']['label']}")
        return
    if not args.selector:
        parser.error("a selector or --list/--stats/--validate is required")
    case = select_case(cases, args.selector)
    if args.show:
        print((CASES / case["case_id"] / "vigil.toml").read_text(), end="")
        return
    validate_file_hashes()
    if case.get("unsupported_requirements"):
        raise SystemExit("Unimplemented upstream requirements: " + "; ".join(case["unsupported_requirements"]))
    command = slang_command(case, elaborate=args.elaborate)
    print(shlex.join(command), flush=True)
    if args.print_command:
        return
    if not SLANG.is_file():
        raise SystemExit(f"Slang executable not found: {SLANG}; install Slang on PATH or set SLANG_ROOT")
    for requirement in case["build"].get("required_harness", []):
        print(f"UNIMPLEMENTED HARNESS REQUIREMENT: {requirement}", flush=True)
    subprocess.run(command, cwd=ROOT, check=True, timeout=120)
    mode = "elaboration" if args.elaborate else "parse-only"
    print(f"PASS {case['case_id']} ({mode}; no proof run)")


if __name__ == "__main__":
    main()
