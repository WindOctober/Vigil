#!/usr/bin/env python3
"""Convert vigil.toml benchmarks to sound SBY, nuXmv (bit/word), and EBMC inputs.

Generated artifacts are always written outside Vigil/benchmark/.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict
import json
import os
from pathlib import Path
import re
import shutil
import sys

TOOLS_DIR = Path(__file__).resolve().parent
BENCHMARK_ROOT = TOOLS_DIR.parent
WORKSPACE_ROOT = BENCHMARK_ROOT.parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from baselines import (  # noqa: E402
    Manifest,
    ManifestError,
    convert_case,
    convert_ebmc,
    discover_cases,
    load_manifest,
)

ALL_BACKENDS = ("sby", "nuxmv-bit", "nuxmv-rlive", "nuxmv-word", "ebmc")


def load_tools_env(env_file: Path) -> None:
    """Apply simple KEY=VALUE / export KEY=VALUE assignments from tools/.env."""
    if not env_file.is_file():
        return
    env = dict(os.environ)
    for raw in env_file.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("export "):
            line = line[7:].strip()
        if "=" not in line:
            continue
        key, val = line.split("=", 1)
        key = key.strip()
        val = val.strip()
        if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
            val = val[1:-1]

        def expand(m: re.Match[str]) -> str:
            expr = m.group(1) or m.group(2)
            if ":-" in expr:
                var, default = expr.split(":-", 1)
                return env.get(var) or default
            return env.get(expr, "")

        val = re.sub(r"\$\{([^}]+)\}|\$([A-Za-z_][A-Za-z0-9_]*)", expand, val)
        env[key] = val
    os.environ.update(env)


def resolve_cases(case: Path | None, suite: str) -> list[Path]:
    if case is not None:
        return [case.resolve()]
    if suite == "all":
        return list(discover_cases(BENCHMARK_ROOT))
    if suite in ("Liveness", "Hard"):
        return sorted((BENCHMARK_ROOT / suite / "cases").glob("*/vigil.toml"))
    raise ValueError(f"unknown suite: {suite}")


def convert_one(
    manifest: Manifest,
    out_dir: Path,
    backend: str,
    assertion: str | None,
    *,
    cover: bool,
    ebmc_engine: str,
    ebmc_timeout: int,
) -> dict:
    if out_dir.exists():
        shutil.rmtree(out_dir)
    if backend == "ebmc":
        return convert_ebmc(
            manifest,
            out_dir,
            target=assertion,
            engine=ebmc_engine,
            ebmc=os.environ.get("EBMC_BIN", "ebmc"),
            timeout=ebmc_timeout,
        )
    res = convert_case(manifest, out_dir, backend, assertion=assertion, cover=cover)
    return dict(asdict(res), backend=backend, assertion=assertion)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--case", type=Path, help="Single vigil.toml manifest to convert")
    group.add_argument("--suite", choices=("Liveness", "Hard", "all"), help="Benchmark suite")
    parser.add_argument(
        "--out-dir",
        type=Path,
        required=True,
        help="Output directory (must be outside Vigil/benchmark/)",
    )
    parser.add_argument(
        "--backend",
        nargs="+",
        choices=(*ALL_BACKENDS, "all"),
        default=["all"],
        help="Backends to generate (default: all)",
    )
    parser.add_argument("--target", help="Single target assertion (for --case)")
    parser.add_argument("--cover", action="store_true", help="Include SBY cover task")
    parser.add_argument(
        "--ebmc-engine",
        choices=("bdd", "ic3", "new-ic3", "k-induction"),
        default="bdd",
        help="EBMC engine (default: bdd; ic3/new-ic3 fail closed on stateful liveness)",
    )
    parser.add_argument("--ebmc-timeout", type=int, default=10)
    parser.add_argument(
        "--tools-env",
        type=Path,
        default=WORKSPACE_ROOT / "tools/.env",
        help="Optional .env file with tool paths (default: tools/.env)",
    )
    args = parser.parse_args(argv)

    out_root = args.out_dir.resolve()
    if out_root.is_relative_to(BENCHMARK_ROOT.resolve()):
        parser.error(f"--out-dir must be outside {BENCHMARK_ROOT}")

    load_tools_env(args.tools_env)
    backends = list(ALL_BACKENDS) if "all" in args.backend else list(dict.fromkeys(args.backend))
    cases = resolve_cases(args.case, args.suite or "")
    out_root.mkdir(parents=True, exist_ok=True)

    summary = {"backends": backends, "total_cases": len(cases), "counts": {}, "cases": []}
    counts: dict[str, Counter[str]] = {b: Counter() for b in backends}

    for path in cases:
        try:
            m = load_manifest(path)
        except ManifestError as exc:
            summary["cases"].append({"path": str(path), "error": str(exc)})
            for b in backends:
                counts[b]["MANIFEST_ERROR"] += 1
            continue
        entry = {"id": m.id, "suite": m.suite, "path": str(path), "results": {}}
        for b in backends:
            case_out = out_root / b / m.id
            res = convert_one(
                m,
                case_out,
                b,
                args.target,
                cover=args.cover,
                ebmc_engine=args.ebmc_engine,
                ebmc_timeout=args.ebmc_timeout,
            )
            status = res.get("status", "UNKNOWN")
            reason = res.get("reason") or ""
            counts[b][f"{status}:{reason}" if reason else status] += 1
            entry["results"][b] = {"status": status, "reason": reason}
        summary["cases"].append(entry)

    summary["counts"] = {b: dict(sorted(c.items())) for b, c in counts.items()}
    (out_root / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary["counts"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
