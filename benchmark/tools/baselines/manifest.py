"""Version 1 case schema. Requires Python 3.11 for stdlib tomllib."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re

try:
    import tomllib
except ModuleNotFoundError:  # Python 3.10 client, stdlib-only parser subprocess
    tomllib = None

BENCHMARK = Path(__file__).resolve().parents[2]


class ManifestError(ValueError):
    pass


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ManifestError(message)


def table(d, fields, required, path):
    require(isinstance(d, dict), f"{path}: expected table")
    extra = d.keys() - set(fields.split())
    missing = set(required.split()) - d.keys()
    require(
        not extra and not missing, f"{path}: unknown {sorted(extra)}, missing {sorted(missing)}"
    )


def typed(x, t, key):
    require(type(x) is t, f"{key}: expected {t.__name__}")
    return x


def strings(x, key):
    return [typed(v, str, key) for v in typed(x, list, key)]


def enum(d, key, values):
    v = d.setdefault(key, values[0])
    require(v in values, f"invalid {key}: {v}")
    return v


@dataclass(frozen=True)
class Manifest:
    path: Path
    id: str
    suite: str
    top: str
    files: tuple[Path, ...]
    include_dirs: tuple[Path, ...]
    defines: list[str]
    parameters: dict[str, int | str]
    allow_hierarchical_const: bool
    undriven_nets: str
    input_domain: str
    reset_mode: str
    resets: list[dict]
    clocks: list[dict]
    initialization: dict
    targets: list[str] | str
    unsupported_requirements: list[str]


def load_manifest(path: Path | str) -> Manifest:
    p = Path(path).resolve()
    require(p.suffix == ".toml", "expected a .toml case")
    try:
        if tomllib is None:
            import json
            import subprocess

            parse = "import sys,tomllib,json; json.dump(tomllib.load(sys.stdin.buffer),sys.stdout)"
            with p.open("rb") as f:
                proc = subprocess.run(["python3.11", "-c", parse], stdin=f, capture_output=True)
            require(not proc.returncode, proc.stderr.decode(errors="replace").strip())
            m = json.loads(proc.stdout)
        else:
            with p.open("rb") as f:
                m = tomllib.load(f)
    except (OSError, ValueError) as e:
        raise ManifestError(f"{p}: {e}") from e
    table(
        m,
        "version suite unsupported_requirements design verify clock reset reset_mode initialization",
        "version design verify clock",
        "case",
    )
    require(typed(m["version"], int, "version") == 1, "expected version = 1")
    d = m["design"]
    table(
        d,
        "top files include_dirs defines parameters allow_hierarchical_const input_domain undriven_nets",
        "files top",
        "design",
    )
    top = typed(d["top"], str, "top")
    require(bool(top.strip()), "empty top")

    def paths(key, directory=False):
        ans = []
        for s in strings(d.get(key, []), key):
            require(s and not Path(s).is_absolute(), f"{key}: expected relative path")
            q = (p.parent / s).resolve()
            require(q.is_dir() if directory else q.is_file(), f"missing {key}: {q}")
            ans.append(q)
        return tuple(ans)

    files = paths("files")
    require(bool(files), "empty files")
    params = typed(d.get("parameters", {}), dict, "parameters")
    for k, v in params.items():
        require(
            re.fullmatch(r"[A-Za-z0-9_]+", k)
            and (type(v) is str or type(v) is int and -(2**63) <= v < 2**63),
            f"invalid parameter: {k}",
        )
    table(m["verify"], "targets", "targets", "verify")
    targets = m["verify"]["targets"]
    if targets != "all":
        targets = strings(targets, "targets")
        require(targets and all(targets) and len(targets) == len(set(targets)), "invalid targets")
    clocks = typed(m["clock"], list, "clock")
    names = set()
    rates = set()
    owned = set()
    for c in clocks:
        table(
            c,
            "signal initial_phase change_phase progress inputs rate_inputs rate_edges interval",
            "signal",
            "clock",
        )
        n = typed(c["signal"], str, "clock.signal")
        require(n.strip() and n not in names, f"empty/duplicate clock: {n}")
        names.add(n)
        for k, allowed in [("initial_phase", range(4)), ("change_phase", (0, 2))]:
            if k in c:
                require(typed(c[k], int, k) in allowed, f"invalid {k}")
        typed(c.setdefault("progress", False), bool, "progress")
        owned.update(strings(c.setdefault("inputs", []), "inputs"))
        for s in strings(c.setdefault("rate_inputs", []), "rate_inputs"):
            require(s.strip() and s not in rates, f"invalid rate_input: {s}")
            rates.add(s)
        enum(c, "rate_edges", ["posedge", "both_edges"])
        if "interval" in c:
            i = c["interval"]
            table(
                i,
                "reference min_edges max_edges reference_edges child_edges initial_gap",
                "reference min_edges max_edges",
                "interval",
            )
            ref = typed(i["reference"], str, "reference")
            require(ref.strip() and ref != n, "invalid reference")
            require(
                0
                < typed(i["min_edges"], int, "min_edges")
                <= typed(i["max_edges"], int, "max_edges")
                < 2**32 - 1,
                "invalid edge bounds",
            )
            for k in ("child_edges", "reference_edges"):
                enum(i, k, ["both_edges", "posedge"])
            if "initial_gap" in i:
                require(
                    0 <= typed(i["initial_gap"], int, "initial_gap") <= i["max_edges"],
                    "invalid initial_gap",
                )
    require(
        clocks and not (rates & (names | owned) or owned & names),
        "missing clock or conflicting clock/input ownership",
    )
    refs = {c["signal"]: c["interval"]["reference"] for c in clocks if "interval" in c}
    for n in refs:
        seen = set()
        while n in refs:
            require(n not in seen, "interval cycle")
            seen.add(n)
            n = refs[n]
        require(n in names, f"unknown reference clock: {n}")
    init = m.get("initialization", {"kind": "source"})
    typed(init, dict, "initialization")
    kind = typed(init.get("kind"), str, "initialization.kind")
    resets = typed(m.get("reset", []), list, "reset")
    reset_names = set()
    if kind == "sequence":
        table(init, "kind scope steps uninitialized", "steps kind", "initialization")
        enum(init, "uninitialized", ["language_default", "symbolic_bits"])
        if "scope" in init:
            typed(init["scope"], str, "scope")
        steps = typed(init["steps"], list, "steps")
        require(2 <= len(steps) <= 257, "expected 2..257 boundaries")
        for j, s in enumerate(steps):
            table(s, "assume hold", "assume", "startup boundary")
            typed(s["assume"], str, "assume")
            strings(s.setdefault("hold", []), "hold")
            require(j or not s["hold"], "first boundary cannot hold")
    elif kind == "reset":
        table(init, "kind signal active_level", "kind signal active_level", "initialization")
        startup = {k: init[k] for k in ("signal", "active_level")}
        typed(startup["active_level"], int, "active_level")
        if startup not in resets:
            resets.append(startup)
    else:
        require(kind in ("source", "symbolic"), f"unknown initialization: {kind}")
        table(init, "kind", "kind", "initialization")
    for r in resets:
        table(r, "signal active_level", "signal active_level", "reset")
        s = typed(r["signal"], str, "reset.signal")
        require(
            s.strip()
            and s not in names | rates | reset_names
            and typed(r["active_level"], int, "active_level") in (0, 1),
            f"invalid/conflicting reset: {s}",
        )
        reset_names.add(s)
    return Manifest(
        p,
        p.parent.name if p.stem == "vigil" else p.stem.removesuffix(".vigil"),
        typed(m.get("suite", ""), str, "suite"),
        top,
        files,
        paths("include_dirs", True),
        strings(d.get("defines", []), "defines"),
        params,
        typed(d.get("allow_hierarchical_const", False), bool, "allow_hierarchical_const"),
        enum(d, "undriven_nets", ["ieee", "symbolic"]),
        enum(d, "input_domain", ["two_state", "four_state"]),
        enum(m, "reset_mode", ["locked", "dynamic"]),
        resets,
        clocks,
        init,
        targets,
        strings(m.get("unsupported_requirements", []), "unsupported_requirements"),
    )


def discover_cases(root: Path = BENCHMARK):
    for suite in ("Liveness", "Hard"):
        yield from sorted(Path(root).glob(f"{suite}/cases/*/vigil.toml"))
