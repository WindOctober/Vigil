#!/usr/bin/env python3
"""Parallel benchmark runner for SBY, nuXmv (bit/word), and EBMC with strict time/RAM caps.

Enforces:
  - Per-case wall-clock timeout (default: 1800s / 30 min)
  - Per-case process-tree RSS cap (default: 16 GiB)
  - Global aggregate RSS cap across all workers (default: 64 GiB)
  - Ephemeral scratch under /tmp (auto-cleaned per case)
  - Incremental resumable logging to <out-dir>/results.jsonl + SUMMARY.{csv,md}
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
import json
import os
import re
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

TOOLS_DIR = Path(__file__).resolve().parent
BENCHMARK_ROOT = TOOLS_DIR.parent
WORKSPACE_ROOT = BENCHMARK_ROOT.parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from baselines import (
    ManifestError,
    convert_case,
    convert_ebmc,
    load_manifest,
)  # noqa: E402
from convert_baselines import ALL_BACKENDS, load_tools_env  # noqa: E402


def _session_pids(sid: int) -> list[int]:
    """Return PIDs belonging to Linux session `sid` (or process group `sid`)."""
    pids: list[int] = []
    proc = Path("/proc")
    for entry in proc.iterdir():
        if not entry.name.isdigit():
            continue
        try:
            stat = (entry / "stat").read_text()
            rparen = stat.rfind(")")
            if rparen == -1:
                continue
            fields = stat[rparen + 2 :].split()
            # fields: [0]=state, [1]=ppid, [2]=pgrp, [3]=session
            if (
                len(fields) >= 4
                and fields[0] not in ("Z", "X")
                and (int(fields[3]) == sid or int(fields[2]) == sid)
            ):
                pids.append(int(entry.name))
        except OSError:
            continue
    return pids


def pgid_rss_kib(sid: int) -> int:
    """Sum VmRSS (KiB) of all Linux processes in session/process group `sid`."""
    total = 0
    for pid in _session_pids(sid):
        try:
            for line in Path(f"/proc/{pid}/status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    total += int(line.split()[1])
                    break
        except OSError:
            continue
    return total


def kill_pgid(sid: int) -> None:
    """SIGKILL every process in session `sid`, including children that called setpgid()."""
    for _ in range(3):
        try:
            os.killpg(sid, signal.SIGKILL)
        except OSError:
            pass
        pids = _session_pids(sid)
        if not pids:
            break
        for pid in pids:
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
        time.sleep(0.02)


class ActiveTracker:
    """Track active worker process groups to enforce the global aggregate RSS ceiling."""

    def __init__(self, total_mem_kib: int):
        self.total_mem_kib = total_mem_kib
        self.lock = threading.Lock()
        self.active: dict[int, dict] = {}  # pgid -> {"rss": int, "killed_total_oom": bool}

    def register(self, pgid: int) -> None:
        with self.lock:
            self.active[pgid] = {"rss": 0, "killed_total_oom": False}

    def unregister(self, pgid: int) -> bool:
        with self.lock:
            info = self.active.pop(pgid, None)
            return bool(info and info["killed_total_oom"])

    def update(self, pgid: int, rss_kib: int) -> bool:
        with self.lock:
            if pgid in self.active:
                self.active[pgid]["rss"] = rss_kib
            total = sum(v["rss"] for v in self.active.values())
            if total > self.total_mem_kib and self.active:
                victim = max(self.active, key=lambda p: self.active[p]["rss"])
                self.active[victim]["killed_total_oom"] = True
                kill_pgid(victim)
                return victim == pgid
            return False

    def aggregate_rss_kib(self) -> int:
        with self.lock:
            return sum(v["rss"] for v in self.active.values())


def run_bounded(
    cmd: list[str],
    cwd: Path,
    timeout_s: float,
    max_mem_kib: int,
    tracker: ActiveTracker,
) -> dict:
    start = time.monotonic()
    out_file = cwd / "_solver_stdout.log"
    err_file = cwd / "_solver_stderr.log"
    peak_rss_kib = 0
    termination = None

    with out_file.open("wb") as fout, err_file.open("wb") as ferr:
        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            stdin=subprocess.DEVNULL,
            stdout=fout,
            stderr=ferr,
            start_new_session=True,
        )
        pgid = proc.pid
        tracker.register(pgid)
        try:
            while True:
                rc = proc.poll()
                rss = pgid_rss_kib(pgid)
                if rss > peak_rss_kib:
                    peak_rss_kib = rss
                killed_total = tracker.update(pgid, rss)
                if rc is not None:
                    break
                if killed_total:
                    termination = "OOM_TOTAL_CAP"
                    kill_pgid(pgid)
                    break
                if rss > max_mem_kib:
                    termination = "OOM"
                    kill_pgid(pgid)
                    break
                if time.monotonic() - start >= timeout_s:
                    termination = "TIMEOUT"
                    kill_pgid(pgid)
                    break
                time.sleep(0.05)
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                kill_pgid(pgid)
                proc.wait(timeout=5)
        finally:
            if tracker.unregister(pgid) and termination is None:
                termination = "OOM_TOTAL_CAP"
            kill_pgid(pgid)

    elapsed = time.monotonic() - start

    def tail(path, size):
        with path.open("rb") as stream:
            length = stream.seek(0, os.SEEK_END)
            stream.seek(max(0, length - size))
            return stream.read().decode("utf-8", errors="replace")

    stdout_tail = tail(out_file, 6000)
    stderr_tail = tail(err_file, 4000)
    return {
        "returncode": proc.returncode,
        "termination": termination,
        "elapsed": elapsed,
        "peak_rss_mib": round(peak_rss_kib / 1024.0, 2),
        "stdout_path": out_file,
        "stdout_tail": stdout_tail,
        "stderr_tail": stderr_tail,
    }


def classify_verdict(backend: str, run: dict) -> tuple[str, str]:
    if run["termination"] in ("TIMEOUT", "OOM", "OOM_TOTAL_CAP"):
        return run["termination"], ""
    out = run["stdout_tail"]
    err = run["stderr_tail"]
    both = out + "\n" + err
    rc = run["returncode"]
    if backend == "sby":
        if "DONE (PASS" in both:
            return "PROVED", ""
        if "DONE (FAIL" in both:
            return "DISPROVED", ""
        if "DONE (UNKNOWN" in both:
            return "UNKNOWN", ""
        return "ERROR", f"rc={rc}: {both[-400:].strip()}"
    if backend in ("nuxmv-bit", "nuxmv-rlive", "nuxmv-word"):
        # A counterexample may follow the verdict by many megabytes. Only
        # trust nuXmv's specification result, not a string inside the trace.
        inconclusive = False
        with run["stdout_path"].open("rb") as stream:
            for line in stream:
                stripped = line.strip()
                match = re.fullmatch(rb"-- (?:LTL )?specification .+ is (true|false)", stripped)
                if match and rc == 0:
                    return ("PROVED" if match[1] == b"true" else "DISPROVED"), ""
                if stripped.startswith(b"-- no proof or counterexample found"):
                    inconclusive = True
        if inconclusive and rc == 0:
            return "UNKNOWN", ""
        return "ERROR", f"rc={rc}: {both[-400:].strip()}"
    if backend == "ebmc":
        lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
        if any(ln.endswith(": PROVED") or " PROVED" in ln for ln in lines):
            return "PROVED", ""
        if any(ln.endswith(": REFUTED") or " REFUTED" in ln for ln in lines):
            return "DISPROVED", ""
        if any("UNKNOWN" in ln or "INCONCLUSIVE" in ln for ln in lines):
            return "UNKNOWN", ""
        return "ERROR", f"rc={rc}: {both[-400:].strip()}"
    return "ERROR", f"unknown backend {backend}"


def execute_task(
    case_path: Path,
    backend: str,
    timeout_s: float,
    max_mem_kib: int,
    tracker: ActiveTracker,
    scratch_root: Path,
    nuxmv_bit_alg: str,
    ebmc_engine: str,
) -> dict:
    kind = "Hard" if "/Hard/" in str(case_path) else "Liveness"
    t0 = time.monotonic()
    try:
        m = load_manifest(case_path)
    except ManifestError as exc:
        return {
            "case_id": case_path.parent.name,
            "kind": kind,
            "suite": "",
            "backend": backend,
            "status": "ERROR",
            "conversion_status": "MANIFEST_ERROR",
            "conversion_reason": "manifest",
            "wall_seconds": round(time.monotonic() - t0, 3),
            "convert_seconds": round(time.monotonic() - t0, 3),
            "solve_seconds": 0.0,
            "peak_rss_mib": 0.0,
            "returncode": None,
            "detail": str(exc)[:400],
        }

    # Wait briefly if aggregate RSS is already close to the global cap.
    while tracker.aggregate_rss_kib() > int(tracker.total_mem_kib * 0.85):
        time.sleep(0.5)

    work = Path(tempfile.mkdtemp(prefix=f"{backend}_{m.id}_", dir=scratch_root))
    try:
        tc0 = time.monotonic()
        if backend == "ebmc":
            conv = convert_ebmc(
                m,
                work,
                engine=ebmc_engine,
                ebmc=os.environ.get("EBMC_BIN", "ebmc"),
                timeout=30,
            )
            conv_status = conv.get("status", "UNSUPPORTED")
            conv_reason = conv.get("reason") or ""
            conv_detail = conv.get("detail") or ""
            ready = conv_status == "READY"
        else:
            res = convert_case(m, work, backend)
            conv_status = res.status
            conv_reason = res.reason
            conv_detail = res.detail
            ready = conv_status == "OK"
        conv_s = time.monotonic() - tc0

        if not ready:
            return {
                "case_id": m.id,
                "kind": kind,
                "suite": m.suite,
                "backend": backend,
                "status": "UNSUPPORTED",
                "conversion_status": conv_status,
                "conversion_reason": conv_reason,
                "wall_seconds": round(time.monotonic() - t0, 3),
                "convert_seconds": round(conv_s, 3),
                "solve_seconds": 0.0,
                "peak_rss_mib": 0.0,
                "returncode": None,
                "detail": str(conv_detail)[:400],
            }

        remaining = max(1.0, timeout_s - conv_s)
        if backend == "sby":
            cmd = [os.environ.get("SBY_BIN", "sby"), "-f", "case.sby"]
        elif backend in ("nuxmv-bit", "nuxmv-rlive"):
            alg = "rlive" if backend == "nuxmv-rlive" else nuxmv_bit_alg
            cmd = [
                os.environ.get("NUXMV_BIN", "nuXmv"),
                "-s",
                "-source",
                f"verify_{alg}.commands",
            ]
        elif backend == "nuxmv-word":
            cmd = [
                os.environ.get("NUXMV_BIN", "nuXmv"),
                "-s",
                "-source",
                "verify_wl.commands",
            ]
        elif backend == "ebmc":
            cmd = [str(work / "run_ebmc.sh")]
        else:
            raise ValueError(backend)

        run = run_bounded(cmd, work, remaining, max_mem_kib, tracker)
        status, err_detail = classify_verdict(backend, run)
        return {
            "case_id": m.id,
            "kind": kind,
            "suite": m.suite,
            "backend": backend,
            "status": status,
            "conversion_status": conv_status,
            "conversion_reason": conv_reason,
            "wall_seconds": round(time.monotonic() - t0, 3),
            "convert_seconds": round(conv_s, 3),
            "solve_seconds": round(run["elapsed"], 3),
            "peak_rss_mib": run["peak_rss_mib"],
            "returncode": run["returncode"],
            "detail": err_detail[:400],
        }
    finally:
        shutil.rmtree(work, ignore_errors=True)


def write_summaries(out_dir: Path, records: list[dict]) -> None:
    fields = [
        "kind",
        "suite",
        "case_id",
        "backend",
        "status",
        "conversion_status",
        "conversion_reason",
        "wall_seconds",
        "convert_seconds",
        "solve_seconds",
        "peak_rss_mib",
        "returncode",
        "detail",
    ]
    with (out_dir / "SUMMARY.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for r in sorted(records, key=lambda x: (x["kind"], x["backend"], x["case_id"])):
            w.writerow({k: r.get(k, "") for k in fields})

    by_kb: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    for r in records:
        by_kb[(r["kind"], r["backend"])][r["status"]] += 1

    cols = [
        "PROVED",
        "DISPROVED",
        "TIMEOUT",
        "OOM",
        "OOM_TOTAL_CAP",
        "UNSUPPORTED",
        "UNKNOWN",
        "ERROR",
    ]
    lines = [
        "# Baseline Evaluation Summary",
        "",
        "| Suite | Backend | Total | " + " | ".join(cols) + " |",
        "| --- | --- | ---: | " + " | ".join("---:" for _ in cols) + " |",
    ]
    for (kind, backend), cnt in sorted(by_kb.items()):
        tot = sum(cnt.values())
        vals = " | ".join(str(cnt.get(c, 0)) for c in cols)
        lines.append(f"| {kind} | {backend} | {tot} | {vals} |")
    lines.append("")
    (out_dir / "SUMMARY.md").write_text("\n".join(lines) + "\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=("Hard", "Liveness", "all"), default="all")
    parser.add_argument(
        "--backend",
        nargs="+",
        choices=(*ALL_BACKENDS, "all"),
        default=["all"],
    )
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--timeout", type=float, default=1800.0, help="Per-case timeout (s)")
    parser.add_argument("--max-mem-gb", type=float, default=16.0, help="Per-case RSS cap (GiB)")
    parser.add_argument("--total-mem-gb", type=float, default=64.0, help="Total RSS cap (GiB)")
    parser.add_argument("--nuxmv-bit-alg", choices=("klive", "rlive", "l2s"), default="klive")
    parser.add_argument(
        "--ebmc-engine", choices=("bdd", "ic3", "new-ic3", "k-induction"), default="bdd"
    )
    parser.add_argument(
        "--resume",
        action="store_true",
        help="Skip (backend, case_id) already in results.jsonl",
    )
    parser.add_argument("--case-filter", help="Optional regex filter on case_id")
    parser.add_argument("--tools-env", type=Path, default=WORKSPACE_ROOT / "tools/.env")
    args = parser.parse_args(argv)

    out_dir = args.out_dir.resolve()
    if out_dir.is_relative_to(BENCHMARK_ROOT.resolve()):
        parser.error(f"--out-dir must be outside {BENCHMARK_ROOT}")
    out_dir.mkdir(parents=True, exist_ok=True)
    load_tools_env(args.tools_env)

    backends = list(ALL_BACKENDS) if "all" in args.backend else list(dict.fromkeys(args.backend))
    if args.suite == "all":
        # Run Hard first, then Liveness
        cases = sorted((BENCHMARK_ROOT / "Hard/cases").glob("*/vigil.toml")) + sorted(
            (BENCHMARK_ROOT / "Liveness/cases").glob("*/vigil.toml")
        )
    else:
        cases = sorted((BENCHMARK_ROOT / args.suite / "cases").glob("*/vigil.toml"))
    if args.case_filter:
        pat = re.compile(args.case_filter)
        cases = [p for p in cases if pat.search(p.parent.name)]

    results_path = out_dir / "results.jsonl"
    existing: dict[tuple[str, str], dict] = {}
    if args.resume and results_path.is_file():
        for line in results_path.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            existing[(r["backend"], r["case_id"])] = r

    todo = [(p, b) for p in cases for b in backends if (b, p.parent.name) not in existing]
    print(
        f"[run_baselines] total_pairs={len(cases)*len(backends)}, skipped={len(existing)}, todo={len(todo)}, "
        f"workers={args.workers}, timeout={args.timeout}s, cap={args.max_mem_gb}G/case, {args.total_mem_gb}G/total",
        flush=True,
    )

    scratch_root = Path(tempfile.mkdtemp(prefix="vigil_baseline_work_", dir="/tmp"))
    tracker = ActiveTracker(int(args.total_mem_gb * 1024 * 1024))
    max_mem_kib = int(args.max_mem_gb * 1024 * 1024)
    records = list(existing.values())
    write_lock = threading.Lock()
    done_count = 0

    def run_and_record(pair: tuple[Path, str]) -> None:
        nonlocal done_count
        case_path, backend = pair
        rec = execute_task(
            case_path,
            backend,
            args.timeout,
            max_mem_kib,
            tracker,
            scratch_root,
            args.nuxmv_bit_alg,
            args.ebmc_engine,
        )
        with write_lock:
            done_count += 1
            records.append(rec)
            with results_path.open("a") as f:
                f.write(json.dumps(rec, sort_keys=True) + "\n")
            if done_count % 10 == 0 or done_count == len(todo):
                write_summaries(out_dir, records)
            print(
                f"[{done_count}/{len(todo)}] {rec['kind']:8s} {rec['backend']:10s} {rec['case_id']:30s} "
                f"-> {rec['status']:11s} ({rec['wall_seconds']:.1f}s, {rec['peak_rss_mib']:.0f}MiB) {rec['conversion_reason']}",
                flush=True,
            )

    try:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            list(pool.map(run_and_record, todo))
    finally:
        write_summaries(out_dir, records)
        shutil.rmtree(scratch_root, ignore_errors=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
