#!/usr/bin/env python3
"""Validate vendored benchmark source snapshots and provenance."""

from __future__ import annotations

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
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


def validate_liveness() -> None:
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

def main() -> None:
    validate_liveness()
    print(
        "PASS: source-only benchmark snapshots contain no nested VCS metadata, "
        "lowered derivatives, or files outside their exact closures"
    )


if __name__ == "__main__":
    main()
