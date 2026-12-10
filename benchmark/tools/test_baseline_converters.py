"""Soundness and integration tests for Vigil baseline converters."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS_DIR = Path(__file__).resolve().parent
BENCHMARK_ROOT = TOOLS_DIR.parent
WORKSPACE_ROOT = BENCHMARK_ROOT.parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from baselines import (  # noqa: E402
    convert_btor2_to_vmt,
    convert_case,
    convert_ebmc,
    discover_cases,
    load_manifest,
)
from convert_baselines import load_tools_env  # noqa: E402

load_tools_env(WORKSPACE_ROOT / "tools/.env")


def have_tools(*names: str) -> bool:
    return all(shutil.which(n) is not None for n in names)


def run_nuxmv(cwd: Path, cmd_file: str) -> str:
    p = subprocess.run(
        [os.environ.get("NUXMV_BIN", "nuXmv"), "-s", "-source", cmd_file],
        cwd=cwd,
        text=True,
        capture_output=True,
        # Permit a longer wall budget on shared hosts, never a different
        # expected verdict. The production runner's limits are unaffected.
        timeout=int(os.environ.get("VIGIL_TEST_NUXMV_WORD_TIMEOUT", "90"))
        if cmd_file.startswith("verify_wl")
        else 90,
    )
    if p.returncode != 0:
        raise AssertionError(f"nuXmv failed ({cmd_file}):\n{p.stdout}\n{p.stderr}")
    out = p.stdout
    if "is true" in out:
        return "PROVED"
    if "is false" in out:
        return "DISPROVED"
    raise AssertionError(f"Unclassified nuXmv output ({cmd_file}):\n{out}")


def run_sby(cwd: Path) -> str:
    p = subprocess.run(
        [os.environ.get("SBY_BIN", "sby"), "-f", "case.sby"],
        cwd=cwd,
        text=True,
        capture_output=True,
        timeout=30,
    )
    out = p.stdout + "\n" + p.stderr
    if "DONE (PASS" in out:
        return "PROVED"
    if "DONE (FAIL" in out:
        return "DISPROVED"
    raise AssertionError(f"Unclassified SBY output:\n{out}")


class BaselineConverterTests(unittest.TestCase):
    @unittest.skipUnless(have_tools("yosys", "slang", "sby", "nuXmv"), "formal tools required")
    def test_edge_quotient_against_reference(self):
        from contextlib import nullcontext
        from unittest.mock import patch

        header = "module top(input logic clk, rst, data); "
        clocked = "logic q=0; always_ff @(posedge clk) q<=!q; "
        async_q = "logic q=0; always_ff @(posedge clk or posedge rst) if(rst) q<=0; else q<=!q; "
        seq = "".join(
            f'[[initialization.steps]]\nassume = "clk == {c} && rst == {r} && data == {d}"\n'
            for c, r, d in [(0, 1, 1), (1, 1, 1), (0, 1, 1), (0, 0, 0)]
        )
        lock = '[[reset]]\nsignal="rst"\nactive_level=1\n'
        bound = "logic first=1; always @(posedge clk) first<=0; "
        hist = "first |-> (!$stable(data) && ($rose(data)==data) && ($fell(data)==!data))"
        fixtures = [
            ("source", clocked, "s_eventually q", "", True, "PROVED"),
            ("symbolic", "logic q; always @(posedge clk) q<=0; ", "!q", "", True, "DISPROVED"),
            ("symbolic", bound, hist, "", True, "PROVED"),
            ("source", bound, "first |-> $past(data)", "", True, "DISPROVED"),
            # Unreset history and unreset DUT count see a startup edge; the
            # last prefix boundary has different data, and no active reset.
            (
                "sequence",
                "logic [1:0] n=0; always @(posedge clk) if(n!=2) n<=n+1; ",
                "disable iff(rst) n==1 |-> $past(data)",
                seq + lock,
                True,
                "PROVED",
            ),
            (
                "sequence",
                async_q + "always_comb assume(rst===1'b0); ",
                "s_eventually q",
                seq.replace("data == 0", "data == 1"),
                True,
                "PROVED",
            ),
            ("reset", async_q, "s_eventually q", 'signal="rst"\nactive_level=1\n', True, "PROVED"),
            # Only a *sampled* release premise: between-edge pulses can keep
            # killing q. Treating this as an invariant would incorrectly prove.
            (
                "source",
                async_q + "a: assume property (@(posedge clk) !rst); ",
                "s_eventually q",
                "",
                False,
                "DISPROVED",
            ),
            ("source", clocked + "wire alias_clk=clk; ", "alias_clk", "", False, "DISPROVED"),
            (
                "source",
                clocked + "logic r=0; always @(negedge clk) r<=1; ",
                "s_eventually r",
                "",
                False,
                "PROVED",
            ),
            ("source", clocked, "disable iff(rst) s_eventually q", "", False, "PROVED"),
        ]
        for i, (kind, body, prop, extra, fast, verdict) in enumerate(fixtures):
            with self.subTest(i=i), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d,
                    header + body + f"p: assert property (@(posedge clk) {prop}); endmodule",
                    kind,
                )
                with m.open("a") as f:
                    f.write(extra)
                for reference in (False, True):
                    ctx = (
                        patch("baselines.sby_nuxmv.edge_schedule", return_value=None)
                        if reference
                        else nullcontext()
                    )
                    with ctx:
                        for b, cmd in [
                            ("sby", None),
                            ("nuxmv-bit", "verify_klive.commands"),
                            ("nuxmv-word", "verify_wl.commands"),
                        ]:
                            out = d / f"{b}_{reference}"
                            r = convert_case(m, out, b)
                            self.assertEqual(r.status, "OK", r)
                            self.assertEqual(
                                (out / "edge_wrapper.sv").exists(), fast and not reference
                            )
                            self.assertEqual(run_nuxmv(out, cmd) if cmd else run_sby(out), verdict)

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_edge_phase_and_prefix_witnesses(self):
        from contextlib import nullcontext
        from unittest.mock import patch

        rtl = """module top(input logic clk,data,rst);
          logic [1:0] n=0; logic saved=0, matched=0;
          always @(posedge clk) begin if(n==0) saved<=data;
            if(n==1) matched<=(saved==data); if(n!=3) n<=n+1; end
          p: assert property (@(posedge clk) n==2 |-> matched); endmodule"""
        seq = "".join(
            f'[[initialization.steps]]\nassume="clk == {c}"\n'
            + ('hold=["data"]\n' if i == 3 else "")
            for i, c in enumerate((0, 1, 0, 0, 1, 0))
        )
        cancel = """module top(input logic clk,data,rst);
          a: assume property (@(posedge clk) !rst);
          p: assert property (@(posedge clk) disable iff (rst) s_eventually data); endmodule"""
        for source, kind, config, steps, fast, expected in [
            (rtl, "sequence", "", seq, True, "PROVED"),
            (rtl, "sequence", "", seq.replace('hold=["data"]', ""), True, "DISPROVED"),
            (rtl, "sequence", "initial_phase=1", seq, False, "PROVED"),
            (cancel, "symbolic", "change_phase=0", "", True, "DISPROVED"),
            (
                "module top(input logic clk); logic q=1; always @(negedge clk) q<=0; p: assert property(@(negedge clk) !q); endmodule",
                "source",
                "",
                "",
                True,
                "DISPROVED",
            ),
        ]:
            with self.subTest(
                config=config, expected=expected
            ), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(d, source, kind)
                m.write_text(
                    m.read_text().replace("[initialization]", config + "\n[initialization]") + steps
                )
                for reference in (False, True):
                    out = d / str(reference)
                    with patch(
                        "baselines.sby_nuxmv.edge_schedule", return_value=None
                    ) if reference else nullcontext():
                        r = convert_case(m, out, "nuxmv-bit")
                        self.assertEqual(r.status, "OK", r)
                    self.assertEqual((out / "edge_wrapper.sv").exists(), fast and not reference)
                    self.assertEqual(run_nuxmv(out, "verify_klive.commands"), expected)

    def test_long_nuxmv_counterexample(self):
        from run_baselines import ActiveTracker, classify_verdict, run_bounded

        with tempfile.TemporaryDirectory() as tmp:
            run = run_bounded(
                [
                    sys.executable,
                    "-c",
                    "print('-- LTL specification G grant is false'); "
                    "print('    trace_value = is true\\n' * 1024)",
                ],
                Path(tmp),
                10,
                1024**2,
                ActiveTracker(1024**2),
            )
            self.assertGreater(run["stdout_path"].stat().st_size, 10000)
            self.assertNotIn("specification", run["stdout_tail"])
            for b in ("nuxmv-bit", "nuxmv-word"):
                self.assertEqual(classify_verdict(b, run), ("DISPROVED", ""))
                self.assertEqual(
                    classify_verdict(b, dict(run, termination="TIMEOUT")), ("TIMEOUT", "")
                )

    def test_kill_session_reaps_setpgrp_descendant(self):
        import time
        from run_baselines import ActiveTracker, run_bounded

        with tempfile.TemporaryDirectory() as tmp:
            pid_file = Path(tmp) / "child.pid"
            script = (
                "import os, subprocess, sys, time\n"
                "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'], "
                "preexec_fn=os.setpgrp)\n"
                f"open({str(pid_file)!r}, 'w').write(str(p.pid))\n"
                "time.sleep(60)\n"
            )
            run = run_bounded(
                [sys.executable, "-c", script],
                Path(tmp),
                0.6,
                1024**2,
                ActiveTracker(1024**2),
            )
            self.assertEqual(run["termination"], "TIMEOUT")
            child_pid = int(pid_file.read_text().strip())
            # Child moved to a new process group via setpgrp(), yet shares SID and must be dead.
            time.sleep(0.1)
            stat_path = Path(f"/proc/{child_pid}/stat")
            if stat_path.exists():
                stat = stat_path.read_text()
                state = stat[stat.rfind(")") + 2 :].split()[0]
                self.assertIn(state, ("Z", "X"), stat)

    @unittest.skipUnless(have_tools("slang", "yosys", "nuXmv"), "formal tools required")
    def test_wave5_sequences(self):
        prefix = """module top(input logic clk); logic [3:0] n=0;
        always @(posedge clk) if(n!=15) n<=n+1;"""
        for expr, verdict in [
            ("(n<2)[*2] ##1 n==2 |-> n==2", "PROVED"),
            ("(n<2)[*2] ##1 n==2 |-> 0", "DISPROVED"),
            ("(n==1)[*2] ##1 n==2 |-> 0", "PROVED"),
            ("n==0 |-> strong(##[1:$] (n==1) ##[3:5] (n==4))", "PROVED"),
            ("n==0 |-> strong(##[1:$] (n==1) ##[3:5] (n==6))", "PROVED"),
            ("n<=1 |-> strong(##[1:$] (n==1) ##[3:5] (n==5))", "DISPROVED"),
            ("n==0 |-> strong(##[1:$] (n==1) ##[3:5] (n==3))", "DISPROVED"),
        ]:
            with self.subTest(expr=expr), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d, prefix + f"p: assert property(@(posedge clk) {expr}); endmodule"
                )
                r = convert_case(m, d / "out", "nuxmv-bit")
                self.assertEqual(r.status, "OK", r)
                self.assertEqual(run_nuxmv(d / "out", "verify_klive.commands"), verdict)

    @unittest.skipUnless(have_tools("slang", "yosys", "nuXmv"), "formal tools required")
    def test_wave5_source_certificates(self):
        header = "module top(input logic clk, input logic a); "
        prop = " p: assert property(@(posedge clk) %s); endmodule"
        child = """module child(input logic clk,a,output logic q); logic temp;
                   always @(posedge clk) begin temp=a; q<=temp; end endmodule
                   module tap(input logic v); endmodule """
        enum = """module sub; typedef enum logic [2:0] {IDLE=1, BUSY=7} phase;
                  phase state=BUSY; endmodule """
        loop = """logic [1:0] v; always_comb begin : body int i; for(i=0;i<2;i++) v[i]=1; end """
        for rtl, expected in [
            (
                header + "logic v; always_comb begin bit tmp; tmp=a; v=tmp; end" + prop % "v==a",
                "PROVED",
            ),
            (
                header
                + "logic v; always_comb begin bit tmp; if(a) tmp=1; v=tmp; end"
                + prop % "v==a",
                "two_state_local",
            ),
            (
                header
                + "bit seen; always @(posedge clk) seen<=a;"
                + prop % "(s_eventually always seen) implies (always s_eventually seen)",
                "PROVED",
            ),
            (
                header
                + "bit seen; logic saved; always @(posedge clk) seen<=a; always @(posedge clk) saved<=seen;"
                + prop % "(s_eventually always seen) implies (always s_eventually saved)",
                "two_state_storage",
            ),
            (
                header
                + "logic [1:0] v; always_comb begin case(a) 1'b0:v=2; default:v='x; endcase end"
                + prop % "(v==2)",
                "reachable_or_unexcluded_x",
            ),
            (
                header
                + """typedef bit flag; localparam flag YES=1;
                         function automatic logic f(input logic x); bit val=1; return val & x; endfunction
                         logic v; assign v=f(a);"""
                + prop % "(v==a && YES)",
                "PROVED",
            ),
            (header + "sequence unused; bit x; (a,x=a) ##1 x; endsequence" + prop % "1", "PROVED"),
            (header + "bit q; always @(posedge clk) q<=a;" + prop % "q", "two_state_storage"),
            (header + "int unsigned k;" + prop % "k==0", "two_state_storage"),
            (header + "typedef bit flag; flag q;" + prop % "q", "two_state_local"),
            (
                header + loop + "logic [1:0] arr=0; wire z=arr[body.i];" + prop % "&v",
                "two_state_storage",
            ),
            (
                """module child; logic [1:0] arr=0; endmodule """
                + header
                + "child u();"
                + loop
                + "for(genvar i=0;i<2;i++) begin wire z=u.arr[i]; end "
                + prop % "&v",
                "PROVED",
            ),
            (
                child
                + header
                + "logic q; child u(clk,a,q);"
                + prop % "1"
                + " bind top tap obs(.v(a));",
                "PROVED",
            ),
            (
                child
                + header
                + "logic q; child u(clk,a,q);"
                + prop % "1"
                + " bind child tap obs(.v(temp));",
                "blocking_race",
            ),
            (
                child
                + header
                + "logic q,other; child u(clk,a,q); always @(posedge clk) other<=u.temp;"
                + prop % "other",
                "blocking_race",
            ),
            (
                child.replace("logic temp;", "").replace(
                    "begin temp=a;", "begin : blk logic temp; temp=a;"
                )
                + header
                + "logic q; child u(clk,a,q);"
                + prop % "1",
                "PROVED",
            ),
            (
                enum
                + header
                + "sub u(); wire yes=u.state inside {u.IDLE,u.BUSY};"
                + prop % "yes && u.state != u.IDLE",
                "PROVED",
            ),
            (enum + header + "sub u();" + prop % "u.state == u.IDLE", "DISPROVED"),
        ]:
            with self.subTest(rtl=rtl), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(d, rtl)
                r = convert_case(m, d / "out", "nuxmv-bit")
                if expected in ("PROVED", "DISPROVED"):
                    self.assertEqual(r.status, "OK", r)
                    self.assertEqual(run_nuxmv(d / "out", "verify_klive.commands"), expected)
                else:
                    self.assertEqual((r.status, r.reason), ("UNSUPPORTED", expected), r)

    @unittest.skipUnless(have_tools("slang", "yosys", "nuXmv"), "formal tools required")
    def test_reset_erasure_requires_total_constant_reset(self):
        for update, expected in [
            ("q<=1;", "PROVED"),
            ("q<=0;", "DISPROVED"),
            ("if(data) q<=1;", "language_default_x"),
            ("q<=q;", "language_default_x"),
        ]:
            with self.subTest(update=update), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d,
                    f"""module top(input logic clk,rst,data); logic q;
                    always_ff @(posedge clk or posedge rst) if(rst) begin {update} end else q<=q;
                    p: assert property(@(posedge clk) q); endmodule""",
                    "reset",
                )
                with m.open("a") as f:
                    f.write('signal="rst"\nactive_level=1\n')
                r = convert_case(m, d / "out", "nuxmv-bit")
                if expected == "language_default_x":
                    self.assertEqual(r.reason, expected, r)
                else:
                    self.assertEqual(r.status, "OK", r)
                    self.assertEqual(run_nuxmv(d / "out", "verify_klive.commands"), expected)

    def test_all_340_manifests_parse(self):
        paths = list(discover_cases(BENCHMARK_ROOT))
        self.assertEqual(len(paths), 340)
        for p in paths:
            m = load_manifest(p)
            self.assertTrue(m.top)
            self.assertTrue(m.files)
            self.assertTrue(m.clocks)

    def test_rejects_output_inside_benchmark(self):
        sample = BENCHMARK_ROOT / "Liveness/cases/LIV-000363/vigil.toml"
        bad_out = BENCHMARK_ROOT / "_forbidden_test_out"
        for backend in ("sby", "nuxmv-bit", "nuxmv-word"):
            with self.assertRaises(ValueError):
                convert_case(sample, bad_out, backend)
        with self.assertRaises(ValueError):
            convert_ebmc(sample, bad_out)
        self.assertFalse(bad_out.exists())

    @unittest.skipUnless(have_tools("nuXmv"), "nuXmv required")
    def test_btor2_init_after_state_constant(self):
        # Standard Yosys write_btor order: state declared before constant used in init.
        btor = "\n".join(
            [
                "1 sort bitvec 1",
                "2 sort bitvec 8",
                "3 state 2 x",
                "4 constd 2 3",
                "5 init 2 3 4",
                "6 zero 2",
                "7 eq 1 3 6",
                "8 one 2",
                "9 sub 2 3 8",
                "10 ite 2 7 6 9",
                "11 next 2 3 10",
                "12 one 1",
                "13 output 12 live_en",
                "14 output 7 live_a",
            ]
        )
        with tempfile.TemporaryDirectory(prefix="test_btor_init_") as tmp:
            d = Path(tmp)
            (d / "m.btor2").write_text(btor + "\n")
            convert_btor2_to_vmt(d / "m.btor2", d / "m.vmt", [("live_en", "live_a")], [])
            (d / "run.cmd").write_text(
                "read_vmt_model -i m.vmt\ngo_msat\ncheck_ltlspec_ic3 -i\nquit\n"
            )
            self.assertEqual(run_nuxmv(d, "run.cmd"), "PROVED")

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv", "sby"), "formal tools required")
    def test_bit_word_sby_equivalence_and_unique_case_soundness(self):
        # 1. unique case must NOT treat uncovered arms as don't-care:
        #    s == 2'd2 must keep default y = 2'd3 (not collapse to y = 2'd1).
        # 2. Fair countdown proves; unfair countdown refutes.
        # 3. Inter-edge async-reset glitch refutes; sync reset proves.
        cases = [
            (
                "unique_case_no_fullcase_folding",
                """module top(input logic clk, input logic [1:0] s);
  logic [1:0] y;
  always_comb begin
    y = 2'd3;
    unique case (s)
      2'd0: y = 2'd1;
      2'd1: y = 2'd2;
    endcase
  end
  // If unique case wrongly folded s==2,3 as don't-care, y==3 could be eliminated.
  p_live: assert property (@(posedge clk) s_eventually (y != 2'd3));
endmodule
""",
                "symbolic",
                "DISPROVED",
            ),
            (
                "fair_countdown_proved",
                """module top(input logic clk, input logic en);
  logic [7:0] cnt = 8'd4;
  always_ff @(posedge clk) if (en && cnt != 8'd0) cnt <= cnt - 8'd1;
  fair_en: assume property (@(posedge clk) s_eventually en);
  p_live: assert property (@(posedge clk) s_eventually (cnt == 8'd0));
endmodule
""",
                "source",
                "PROVED",
            ),
            (
                "unfair_countdown_disproved",
                """module top(input logic clk, input logic en);
  logic [7:0] cnt = 8'd4;
  always_ff @(posedge clk) if (en && cnt != 8'd0) cnt <= cnt - 8'd1;
  p_live: assert property (@(posedge clk) s_eventually (cnt == 8'd0));
endmodule
""",
                "source",
                "DISPROVED",
            ),
            (
                "async_reset_glitch_disproved",
                """module top(input logic clk, input logic rst);
  logic q = 1'b0;
  always_ff @(posedge clk or posedge rst) begin
    if (rst) q <= 1'b0;
    else q <= ~q;
  end
  p_live: assert property (@(posedge clk) (s_eventually always !rst) implies (always s_eventually q));
endmodule
""",
                "source",
                "DISPROVED",
            ),
            (
                "sync_reset_proved",
                """module top(input logic clk, input logic rst);
  logic q = 1'b0;
  always_ff @(posedge clk) begin
    if (rst) q <= 1'b0;
    else q <= ~q;
  end
  p_live: assert property (@(posedge clk) (s_eventually always !rst) implies (always s_eventually q));
endmodule
""",
                "source",
                "PROVED",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="test_equiv_") as tmp:
            root = Path(tmp)
            for name, rtl, init_kind, expected in cases:
                cdir = root / "cases" / name
                cdir.mkdir(parents=True)
                (cdir / "design.sv").write_text(rtl)
                (cdir / "vigil.toml").write_text(
                    f'version = 1\nsuite = "test"\n[design]\ntop = "top"\nfiles = ["design.sv"]\n'
                    f'[verify]\ntargets = ["p_live"]\n[[clock]]\nsignal = "clk"\n'
                    f'[initialization]\nkind = "{init_kind}"\n'
                )
                m = load_manifest(cdir / "vigil.toml")
                bdir = root / "out" / name / "bit"
                wdir = root / "out" / name / "word"
                sdir = root / "out" / name / "sby"
                self.assertEqual(convert_case(m, bdir, "nuxmv-bit").status, "OK", name)
                self.assertEqual(convert_case(m, wdir, "nuxmv-word").status, "OK", name)
                self.assertEqual(convert_case(m, sdir, "sby").status, "OK", name)
                self.assertEqual(
                    (bdir / "model/lowered.json").read_bytes(),
                    (wdir / "model/lowered.json").read_bytes(),
                )
                self.assertEqual(
                    run_nuxmv(bdir, "verify_klive.commands"), expected, f"{name} klive"
                )
                self.assertEqual(
                    run_nuxmv(bdir, "verify_rlive.commands"), expected, f"{name} rlive"
                )
                self.assertEqual(run_nuxmv(wdir, "verify_wl.commands"), expected, f"{name} word")
                self.assertEqual(run_sby(sdir), expected, f"{name} sby")

    @unittest.skipUnless(have_tools("nuXmv"), "word solver required")
    def test_sliced_suffix_lassos(self):
        # q alternates forever; p is freely chosen. Include a dead state cycle
        # and a constrained input; neither an initializer nor a next edge may
        # be dropped from the retained cycle.
        prefix = """1 sort bitvec 1
2 state 1 q
3 zero 1
4 one 1
5 init 1 2 3
6 not 1 2
7 next 1 2 6
8 input 1 p
9 state 1 dead
10 next 1 9 9
11 input 1 legal
12 constraint 11
13 bad -11
14 output 4 true
15 output 3 false
16 output 9 dead_debug
"""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "run.cmd").write_text(
                "read_vmt_model -i design.vmt\ngo_msat\ncheck_ltlspec_ic3 -i\nquit\n"
            )
            for en, a, fair, expected, compact in [
                ("p", "q", [], "PROVED", True),
                ("p", "false", [], "DISPROVED", True),
                ("false", "false", [], "PROVED", True),
                ("p", "p", [], "PROVED", True),  # A on the guess step counts!
                ("q", "p", [("true", "p")], "PROVED", True),
                ("q", "false", [("true", "q")], "DISPROVED", True),
                ("q", "p", [("q", "p")], "PROVED", False),
                ("q", "false", [("true", "p"), ("true", "q")], "DISPROVED", False),
            ]:
                for opt in (True, False):
                    with self.subTest(en=en, a=a, fair=fair, opt=opt):
                        btor = d / "input.btor2"
                        btor.write_text(prefix)
                        convert_btor2_to_vmt(
                            btor,
                            d / "design.vmt",
                            [(en, a)],
                            fair,
                            optimize=opt,
                            sliced_path=d / "slice",
                        )
                        text = (d / "design.vmt").read_text()
                        self.assertEqual("suffix_pair" in text, compact and opt)
                        self.assertEqual("n9_pair" in text, not opt)
                        self.assertIn(":invar-property", text)
                        self.assertEqual(run_nuxmv(d, "run.cmd"), expected)
            # Native justice/fair roots, including complemented literals, are
            # not the named Yosys port pairs. Keep all members independently.
            btor.write_text(prefix + "17 justice 2 9 -2\n18 fair 8\n")
            convert_btor2_to_vmt(btor, d / "design.vmt", sliced_path=d / "slice")
            for line in [
                "9 state",
                "10 next",
                "8 input",
                "11 input",
                "12 constraint",
                "13 bad",
                "7 next",
                "5 init",
            ]:
                self.assertIn(line, (d / "slice").read_text())

    @unittest.skipUnless(have_tools("yosys", "slang", "sby", "nuXmv"), "formal tools required")
    def test_async_supercycle_differential(self):
        from contextlib import nullcontext
        from unittest.mock import patch

        rtl = """module top(input logic clk,rst);
        logic q=0, seen=0, retained=0, first=1;
        always @(posedge clk or posedge rst) begin
          seen<=rst;
          if(rst) q<=0; else begin q<=1; retained<=1; end
        end
        always @(posedge clk) first<=0;
        p: assert property (@(posedge clk) %s); endmodule"""
        cases = [
            # If reset is sampled low forever, inter-edge pulses can still
            # clear q before every sample. Tracking those pulses repairs it.
            ("(s_eventually always !rst) implies (always s_eventually q)", None, "DISPROVED"),
            (
                "(s_eventually always !(rst || seen)) implies (always s_eventually q)",
                None,
                "PROVED",
            ),
            ("retained |=> retained", 0, "PROVED"),  # partial reset: retained is not reset!
            ("first |-> (!$stable(rst) && ($rose(rst)==rst) && ($fell(rst)==!rst))", 3, "PROVED"),
            ("first |-> $past(rst)", 2, "DISPROVED"),
            # First edge with no preceding change slot vs one available slot.
            ("first |-> !seen", 1, "PROVED"),
            ("first |-> !seen", 0, "DISPROVED"),
        ]
        for prop, phase, verdict in cases:
            with self.subTest(prop=prop, phase=phase), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                body = rtl % prop
                if prop.startswith("(s_eventually always !rst)"):
                    body = body.replace("seen=0, ", "").replace("seen<=rst;", "")
                m = self._fixture(d, body, "source")
                if phase is not None:
                    m.write_text(
                        m.read_text().replace(
                            "[initialization]", f"initial_phase={phase}\n[initialization]"
                        )
                    )
                for ref in (False, True):
                    with patch(
                        "baselines.sby_nuxmv.edge_schedule", return_value=None
                    ) if ref else nullcontext():
                        for b, cmd in [
                            ("sby", None),
                            ("nuxmv-bit", "verify_klive.commands"),
                            ("nuxmv-word", "verify_wl.commands"),
                        ]:
                            out = d / f"{b}_{ref}"
                            result = convert_case(m, out, b)
                            self.assertEqual(result.status, "OK", result)
                            if not ref:
                                self.assertIn(
                                    "__vigil_async_mid", (out / "edge_wrapper.sv").read_text()
                                )
                            self.assertEqual(run_nuxmv(out, cmd) if cmd else run_sby(out), verdict)

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_general_shadow_differential(self):
        from functools import partial
        from unittest.mock import patch
        from baselines.sv_adapter import contracts

        for prop, expected in [("u |-> v", "PROVED"), ("u |-> x", "DISPROVED")]:
            with tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d,
                    """module top(input clk,slow,x,y);
                logic u=0,v=0; always @(posedge slow) begin u<=x^y; v<=x^y; end
                p: assert property (@(posedge clk) """
                    + prop
                    + "); endmodule",
                    "source",
                )
                m.write_text(
                    m.read_text().replace(
                        "[initialization]",
                        'progress=true\n[[clock]]\nsignal="slow"\nprogress=true\n[initialization]',
                    )
                )
                for opt in (False, True):
                    out = d / str(opt)
                    with patch(
                        "baselines.sby_nuxmv.contracts", partial(contracts, optimize_shadows=opt)
                    ):
                        result = convert_case(m, out, "nuxmv-bit")
                        self.assertEqual(result.status, "OK", result)
                    text = (out / "clock_contract.sv").read_text()
                    self.assertEqual("reg __vigil_hold_y" in text, not opt)
                    self.assertEqual("__vigil_old_y=0;" in text, opt)
                    self.assertIn("y==__vigil_old_y", text)
                    self.assertEqual(run_nuxmv(out, "verify_klive.commands"), expected)

    @unittest.skipUnless(have_tools("yosys", "nuXmv"), "formal tools required")
    def test_aig_rom_and_independent_initial_states(self):
        from baselines.sby_nuxmv import AIGER, yosys

        old = """read_json model/lowered.json
chformal -cover -remove
delete -output
formalff -ff2anyinit
opt -full
techmap
opt -fast
memory_map -formal
simplemap
dffunmap
aigmap
opt_clean
write_aiger -ascii -zinit model/design.aag"""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "model").mkdir()
            (d / "run.cmd").write_text(
                "read_aiger_model -i model/design.aag\nencode_variables\nbuild_boolean_model\ncheck_ltlspec_ic3 -K 1\nquit\n"
            )
            for cond, expected in [
                ("addr[0] == rom[addr][0]", "PROVED"),
                ("(u == v) && (addr[0] == rom[addr][0])", "DISPROVED"),
            ]:
                (d / "top.sv").write_text(
                    """module top(input [7:0] addr);
                (* anyconst *) reg [31:0] frozen;
                reg [7:0] rom [0:255]; integer i;
                initial for(i=0;i<256;i=i+1) rom[i]=(i*7)^8'h12;
                reg u,v,failed=0; always @($global_clock) begin
                u<=addr[0]; v<=addr[0]; if(!("""
                    + cond
                    + """)) failed<=1; end
                always @* assume(frozen[5] == addr[7]);
                always @* assume property(s_eventually(addr[1]));
                always @* assert property(s_eventually(!failed)); endmodule"""
                )
                yosys(
                    d,
                    "prep.ys",
                    "read_verilog -formal top.sv; proc; memory_collect; chformal -lower; write_json model/lowered.json",
                )
                gates = []
                latches = []
                for pipeline in (old, AIGER):
                    yosys(d, "aig.ys", pipeline)
                    header = (d / "model/design.aag").read_text().splitlines()[0].split()
                    gates.append(int(header[5]))
                    latches.append(int(header[3]))
                    self.assertEqual(run_nuxmv(d, "run.cmd"), expected)
                self.assertLess(gates[1], gates[0])
                self.assertGreaterEqual(latches[0] - latches[1], 31)

    def _fixture(self, d, rtl, init="symbolic"):
        (d / "top.sv").write_text(rtl)
        manifest = d / "vigil.toml"
        manifest.write_text(
            f'\nversion = 1\nsuite = "test"\n[design]\ntop = "top"\nfiles = ["top.sv"]\n'
            f'[verify]\ntargets = ["p"]\n[[clock]]\nsignal = "clk"\n[initialization]\nkind = "{init}"\n'
        )
        return manifest

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv", "sby"), "formal tools required")
    def test_wave3_monitors(self):
        prefix = """package buses;
          typedef struct packed {logic a; logic b;} pair;
        endpackage
        module top(input logic clk, input buses::pair bus);
          logic [1:0] phase=0; always_ff @(posedge clk) phase<=phase+1'b1;
          logic a,b,c; assign a=phase==0; assign b=phase==1; assign c=phase==2;
        """
        checks = [
            ("", "a |-> ##1 b", "PROVED"),
            ("", "not (a ##1 b)", "DISPROVED"),
            ("", "not (b ##1 a)", "PROVED"),
            ("", "1 ##1 b", "DISPROVED"),
            ("x: assume property (@(posedge clk) bus.a ##1 bus.b);", "bus.a", "PROVED"),
            (
                "logic first=1; always_ff @(posedge clk) first<=0; "
                "x: assume property (@(posedge clk) bus.a ##1 bus.b);",
                "first |-> bus.b",
                "DISPROVED",
            ),
            ("", "a |-> (a and s_eventually c)", "PROVED"),
            ("", "a |-> (b and s_eventually c)", "DISPROVED"),
            ("", "a |=> s_eventually (b and s_eventually c)", "PROVED"),
            ("", "1 |=> s_eventually (b and s_eventually 0)", "DISPROVED"),
            ("", "a |=> s_eventually (0 and s_eventually c)", "DISPROVED"),
            (
                "logic [1:0] once=0; always_ff @(posedge clk) if(once!=3) once<=once+1;",
                "once==0 |=> s_eventually (once==2 and s_eventually (once==1))",
                "DISPROVED",
            ),
            ("", "a |-> b |=> 0", "PROVED"),
            ("", "a |-> a |=> c", "DISPROVED"),
            (
                "logic first=1; always_ff @(posedge clk) first<=0;",
                "(first |-> $changed({bus.a,bus.b}))",
                "PROVED",
            ),
            ("", "##1 ($changed({bus.a,bus.b}) == (bus != $past(bus)))", "PROVED"),
        ]
        for env, expr, verdict in checks:
            with self.subTest(expr=expr), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d, prefix + env + f" p: assert property (@(posedge clk) {expr}); endmodule"
                )
                for backend, commands in (
                    ("nuxmv-bit", "verify_klive.commands"),
                    ("nuxmv-word", "verify_wl.commands"),
                    ("sby", None),
                ):
                    out = d / backend
                    result = convert_case(m, out, backend)
                    self.assertEqual(result.status, "OK", result)
                    self.assertEqual(
                        run_nuxmv(out, commands) if commands else run_sby(out), verdict
                    )

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_wave3_source_certificates(self):
        child = """module child(input logic clk, input logic s, output logic y);
          logic private_q;
          always @(posedge clk) begin private_q=s; y<=private_q; end
          %s endmodule
        """
        rtl = """module top(input logic clk, input logic s); logic z;
          child dut(clk,s,z); typedef enum logic {NO,YES} flags;
          flags flag=NO; always @(posedge clk) flag <= s ? YES : NO;
          logic v; always_comb begin priority casez(flag) YES: v=1; default: v=0; endcase end
          initial begin #1ps; assert(YES==1) else $fatal; end
          logic marker; always_comb begin int i; for(i=0;i<1;i++) marker=(i==0); assert(1) $error("passive"); end
          property service(a,b); a |-> s_eventually b; endproperty
          p: assert property (@(posedge clk) service(v,flag));
          endmodule"""
        for design, expected in [
            (child % "" + rtl, "OK"),
            (
                child.replace("private_q=s", "private_q=1") % ""
                + rtl.replace("service(v,flag)", "1 |=> z"),
                "OK",
            ),
            (child % "wire reader=private_q;" + rtl, "blocking_race"),
            (
                child % "logic other; always_ff @(posedge clk) other<=private_q;" + rtl,
                "blocking_race",
            ),
            (
                child % ""
                + rtl.replace("casez(flag) YES:", "case(flag) inside [YES:YES]:").replace(
                    "service(v,flag)", "v==flag"
                ),
                "OK",
            ),
            (child % "" + rtl.replace("YES: v=1", "1'b?: v=1"), "case_semantics"),
            (child % "" + rtl.replace("YES==1", "YES==0"), "UNSUPPORTED"),
            (child % "" + rtl.replace("#1ps; assert", "#1ps; v=1; assert"), "UNSUPPORTED"),
            (
                child % "" + rtl.replace('assert(1) $error("passive")', "assert(1) v=0"),
                "UNSUPPORTED",
            ),
        ]:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(d, design)
                r = convert_case(m, d / "out", "nuxmv-bit")
                self.assertIn(expected, (r.status, r.reason), r)
                if expected == "OK":
                    self.assertEqual(run_nuxmv(d / "out", "verify_klive.commands"), "PROVED")

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_constant_permutation_and_private_locals(self):
        body = """module top(input logic clk, input logic s);
          localparam int N=2; localparam logic [1:0] Perm=%s;
          if(1) begin logic [N-1:0] scratch;
            initial begin scratch='0;
              for(int k=0;k<N;k++) begin scratch[Perm[k]]=1'b1; end
              check_perm: assert (&scratch) else $fatal;
            end
          end
          function automatic logic use_local(input logic x);
            const bit one=1'b1; return x & one;
          endfunction
          function automatic bit decide(input logic x);
            if(x) return 1'b1; else return 1'b0;
          endfunction
          logic ok; assign ok=(decide(s)==use_local(s));
          p: assert property (@(posedge clk) ok); endmodule"""
        for perm in ("2'b10", "2'b00"):
            with self.subTest(perm=perm), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(d, body % perm)
                r = convert_case(m, d / "out", "nuxmv-word")
                if perm == "2'b10":
                    self.assertEqual(r.status, "OK", r)
                    self.assertEqual(run_nuxmv(d / "out", "verify_wl.commands"), "PROVED")
                else:
                    self.assertEqual(r.status, "UNSUPPORTED", r)
                    self.assertEqual(r.reason, "reachable_or_unexcluded_x", r)

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_sample_history_and_constant_elaboration(self):
        rtl = """package val_pkg;
          function automatic logic is_one(input logic [1:0] a); return a == 2'd1; endfunction
        endpackage
        module top #(parameter ON=1)(input logic clk);
          typedef enum logic [1:0] {FIRST=0, SECOND=1, LAST=2} state_t;
          state_t state;
          if (!ON) initial $fatal(1,"inactive generate item");
          initial begin
            if (ON) state = FIRST;
            assert (ON) else $fatal(1,"configuration %%d",ON);
            assert (ON) else begin $error("unreachable diagnostic"); $stop; end
            if (!ON) $error("unreachable diagnostic");
          end
          always @(posedge clk) if (state==FIRST) state<=SECOND; else state<=LAST;
          wire [1:0] bus;
          assign bus = state==FIRST ? 2'b10 : 2'b01;
          logic signed [2:0] saved=3'b111;
          always_ff @(posedge clk) saved <= state==FIRST ? 3'sd2 : 3'sd0;
          p: assert property (@(posedge clk) %s);
        endmodule"""
        checks = [
            (
                "(state!=FIRST || ($fell(bus) && !$rose(bus) && !$stable(bus) && $past(saved)<0)) && "
                "(state!=SECOND || ($rose(bus) && !$fell(bus) && !$stable(bus))) && "
                "(state!=LAST || ($stable(bus) && !$rose(bus) && !$fell(bus)))",
                "PROVED",
            ),
            (
                "(state!=SECOND || $past(saved)==-3'sd1) && $onehot(bus) && $onehot0(bus) && "
                "$countones(bus)==1 && !$isunknown(bus) && (val_pkg::is_one(bus)==(state!=FIRST))",
                "PROVED",
            ),
            ("$past(bus)", "DISPROVED"),  # first four-state sample has default X
            ("$stable(bus)", "DISPROVED"),
        ]
        for expr, expected in checks:
            with self.subTest(expr=expr), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(d, rtl % expr, "source")
                for b, commands in (
                    ("nuxmv-bit", "verify_klive.commands"),
                    ("nuxmv-word", "verify_wl.commands"),
                ):
                    r = convert_case(m, d / b, b)
                    self.assertEqual(r.status, "OK", r)
                    self.assertEqual(run_nuxmv(d / b, commands), expected)

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_x_default_certificate(self):
        rtl = """module top(input logic clk, input logic [1:0] sel, output logic y);
          always_comb begin unique case(sel)
          2'd0,2'd1,2'd2: y=1; %s default: y='x;
          endcase end
          p: assert property (@(posedge clk) y);
        endmodule"""
        for arm in ("", "2'd3: y=1;"):
            with tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(d, rtl % arm)
                for b, commands in (
                    ("nuxmv-bit", "verify_klive.commands"),
                    ("nuxmv-word", "verify_wl.commands"),
                ):
                    r = convert_case(m, d / b, b)
                    if arm:
                        self.assertEqual(r.status, "OK", r)
                        self.assertEqual(run_nuxmv(d / b, commands), "PROVED")
                    else:
                        self.assertEqual(r.reason, "reachable_or_unexcluded_x", r)
                        self.assertEqual([x.name for x in (d / b).iterdir()], ["conversion.json"])

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_two_state_sample_default(self):
        rtl = """module top(input logic clk, input bit data);
          logic first=1;
          always @(posedge clk) first<=0;
          p: assert property (@(posedge clk) first |-> (!$past(data) && !$fell(data)
                       && ($rose(data)==data) && ($stable(data)==!data)));
        endmodule"""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            m = self._fixture(d, rtl)
            for b, commands in (
                ("nuxmv-bit", "verify_klive.commands"),
                ("nuxmv-word", "verify_wl.commands"),
            ):
                r = convert_case(m, d / b, b)
                self.assertEqual(r.status, "OK", r)
                self.assertEqual(run_nuxmv(d / b, commands), "PROVED")

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_history_samples_during_disabled_startup(self):
        rtl = """module top(input logic clk, rst, input logic data);
          logic [1:0] count=0;
          always @(posedge clk) if (count!=2) count<=count+1;
          p: assert property (@(posedge clk) disable iff (rst) count==1 |-> $past(data));
        endmodule"""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            m = self._fixture(d, rtl, "sequence")
            with m.open("a") as f:
                for clk, rst, data in [(0, 1, 1), (1, 1, 1), (0, 1, 1), (0, 0, 0)]:
                    f.write(
                        f'[[initialization.steps]]\nassume = "clk == {clk} && rst == {rst} && data == {data}"\n'
                    )
            for b, commands in (
                ("nuxmv-bit", "verify_klive.commands"),
                ("nuxmv-word", "verify_wl.commands"),
            ):
                r = convert_case(m, d / b, b)
                self.assertEqual(r.status, "OK", r)
                self.assertEqual(run_nuxmv(d / b, commands), "PROVED")

    @unittest.skipUnless(have_tools("yosys", "slang", "sby", "nuXmv"), "formal tools required")
    def test_wave4_certified_monitors(self):
        mod = "module top(input logic clk, input logic [2:0] d); "
        cycle = "logic [2:0] n=0; always_ff @(posedge clk) if(n!=7) n<=n+1; "
        fixtures = [
            ("weak goto waits", cycle, "n==0 |-> n<4 throughout (n==2)[->1] ##1 n==3", "PROVED"),
            (
                "weak goto terminal guard",
                cycle,
                "n==0 |-> n<3 throughout (n==2)[->1] ##1 n==3",
                "DISPROVED",
            ),
            ("weak unbounded tail", cycle, "n==0 |=> n==1 ##[1:$] (n==2) ##1 n==4", "PROVED"),
            ("required weak prefix", cycle, "n==0 |=> n==2 ##[1:$] (n==2) ##1 n==4", "DISPROVED"),
            (
                "parameter lower bound",
                cycle + "localparam MIN=2;",
                "n==0 |-> strong(##[MIN:$] n==1)",
                "DISPROVED",
            ),
            ("strong delayed pair", cycle, "n==0 |-> strong(##[1:$] (n==2) ##1 n==3)", "PROVED"),
            (
                "pure return",
                "function bit less(logic [2:0] a,logic [2:0] b); if(a<b) return 1; else return a!=b; endfunction",
                "less(d,0)==(d!=0)",
                "PROVED",
            ),
            (
                "mutable capture",
                "function bit f(logic a,logic b); return a && b && d; endfunction",
                "f(d[0],d[1])",
                "UNSUPPORTED",
            ),
            (
                "private static calls",
                "function logic [1:0] swap(input logic [1:0] a); return {a[0],a[1]}; endfunction logic [1:0] q,r; always_comb begin q=swap(d[1:0]); if(d[0]) r=swap(d[2:1]); else r=0; end",
                "q=={d[0],d[1]} && (!d[0] || r=={d[1],d[2]})",
                "PROVED",
            ),
            (
                "nullary pause",
                'unselected:assert property(@(posedge clk) 0) else begin $error("message"); $stop(); end',
                "1",
                "PROVED",
            ),
            (
                "pause with argument",
                "unselected:assert property(@(posedge clk) 0) else $stop(1);",
                "1",
                "UNSUPPORTED",
            ),
            (
                "fatal on success",
                "unselected:assert property(@(posedge clk) 1) $fatal;",
                "1",
                "UNSUPPORTED",
            ),
            ("enum classification", "", "ENUM", "PROVED"),
            ("enum membership", "", "ENUMSTEP", "PROVED"),
            ("startup assume true", "initial assume (1) else $fatal;", "1", "PROVED"),
            ("startup assume false", "initial assume (0) else $fatal;", "1", "UNSUPPORTED"),
            ("scratch image dead", "", "IMAGE", "PROVED"),
            ("scratch image observable", "", "IMAGE_BAD", "UNSUPPORTED"),
            (
                "argument in diagnostic",
                'unselected: assert property (@(posedge clk) 0) else $warning("%h",d[1]);',
                "1",
                "PROVED",
            ),
            (
                "local nonliteral RHS",
                "wire [2:0] u=d+1; logic q; always_comb begin int t; if(d==0) t=1; else t=u; q=t!=0; end",
                "q==(d!=7)",
                "PROVED",
            ),
            ("variable signed division", "", "DIV_TABLE", "PROVED"),
            (
                "sample defaults",
                cycle,
                "(n==0) |-> ($stable(d & 0) && !$rose({d,1'b1}) && $past({d,1'b1}))",
                "PROVED",
            ),
            (
                "indexed sample",
                cycle,
                "n!=0 |-> $changed(d[n[0]]) == (d[n[0]] != $past(d[n[0]]))",
                "UNSUPPORTED",
            ),
            (
                "computed history",
                cycle,
                "1 |=> $stable(d[n[0]]) == (d[n[0]] == $past(d[n[0]]))",
                "PROVED",
            ),
            ("indexed unknown tap", cycle, "n<2 |-> d[0] == $past(d[n[0]],2)", "DISPROVED"),
            ("valid indexed tap", cycle, "n==3 |-> $past(n[n[0]],2)==0", "PROVED"),
            (
                "enum sample default",
                "typedef enum logic [2:0] {A=1,B=5} T; wire T e=T'(d); logic first=1; always @(posedge clk) first<=0;",
                "first |-> $changed(e)",
                "PROVED",
            ),
            ("two sample lag", cycle, "n==3 |-> $past(n+1,2)==2", "PROVED"),
            (
                "named repetition",
                cycle + "sequence low; n<2 [*2]; endsequence ",
                "n==0 |-> low",
                "PROVED",
            ),
            ("overlapping attempts", cycle, "n<2 |=> (n<3)[*2]", "DISPROVED"),
            ("end of antecedent", cycle, "(n<3)[*3] ##0 n==2 |=> n==3", "PROVED"),
            (
                "young obligation survives witness",
                cycle,
                "n<=1 |-> strong(##[1:$] (n<3)[*2])",
                "DISPROVED",
            ),
            ("trigger and two later hits", cycle, "n==0 |-> strong(##[1:$] (n<3)[*2])", "PROVED"),
            ("active guard vs sampled operand", "", "PROCEDURE", "DISPROVED"),
            ("unguarded outstanding response", cycle, "PENDING", "DISPROVED"),
            (
                "signed quotient and remainder",
                "logic signed [3:0] a; assign a=$signed({1'b1,d});",
                "a==-7 |-> (a / 3 == -2 && a % 3 == -1)",
                "PROVED",
            ),
            ("nonzero divisor", "wire [2:0] b=d|3'd1;", "(d/b)*b+d%b==d", "PROVED"),
            ("possible zero", "wire [2:0] b=d;", "d/b==1", "UNSUPPORTED"),
            ("package argument in generate", cycle, "FORMAL", "PROVED"),
            ("captured free name", cycle, "SHADOW", "UNSUPPORTED"),
            (
                "rate commit",
                "logic [2:0] q; always @(posedge clk) q<=d;",
                "1 |=> q==$past(d)",
                "PROVED",
            ),
            ("rate can change", "", "1 |=> $stable(d)", "DISPROVED"),
            ("symbolic net can change", "wire [2:0] w;", "1 |=> $stable(w)", "DISPROVED"),
            ("undriven storage holds", "logic [2:0] held;", "1 |=> $stable(held)", "PROVED"),
            ("undriven storage not zero", "logic [2:0] held;", "held==0", "DISPROVED"),
            (
                "language default not arbitrary storage",
                "logic [2:0] held;",
                "held==0",
                "UNSUPPORTED",
            ),
            ("IEEE net not anyseq", "wire [2:0] w;", "1 |=> $stable(w)", "UNSUPPORTED"),
            (
                "sporadic falling edge",
                "x: assume property (@(negedge d0) !d0); wire d0=d[0];",
                "1",
                "UNSUPPORTED",
            ),
            ("negedge safety", "", "FALL", "DISPROVED"),
            ("interface connectivity", "bus intf(); assign intf.v=d;", "intf.v==d", "PROVED"),
            (
                "combinational local",
                "logic q; always_comb begin int t; if(d==0) t=1; else t=0; q=t; end",
                "q==(d==0)",
                "PROVED",
            ),
            (
                "derived external edge",
                "wire reset=d[0] && d[1]; logic seen=0; always @(posedge reset) seen<=1;",
                "s_eventually seen",
                "DISPROVED",
            ),
        ]
        for name, body, expr, verdict in fixtures:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                rtl = mod + body + f" p: assert property (@(posedge clk) {expr}); endmodule"
                if expr in ("FORMAL", "SHADOW"):
                    local = "wire [2:0] n=7;" if expr == "SHADOW" else ""
                    rtl = (
                        mod
                        + body
                        + " property test(a); n==0 |-> a==0; endproperty if(1) begin: gen "
                        + local
                        + " p: assert property (@(posedge clk) test(n[1:0])); end endmodule"
                    )
                elif expr == "PROCEDURE":
                    rtl = (
                        mod
                        + "always @(posedge clk) if(!clk) ; else p: assert property(@(posedge clk) s_eventually clk); endmodule"
                    )
                elif expr == "PENDING":
                    rtl = (
                        mod
                        + body
                        + " always @(posedge clk) if(n==1) p: assert property (s_eventually n==0); endmodule"
                    )
                elif expr == "DIV_TABLE":
                    # Independent exhaustive oracle, including signed MIN/-1 overflow.
                    rtl = "module top(input logic clk, input logic signed [1:0] a,b); wire signed [1:0] den=b==0?2'sd1:b; wire signed [1:0] q=a/den, r=a%den; wire [3:0] sel={a,b}; "
                    terms = []
                    for i in range(-2, 2):
                        for j in range(-2, 2):
                            den = j or 1
                            quot = abs(i) // abs(den) * (-1 if (i < 0) != (den < 0) else 1)
                            rem = i - quot * den
                            terms.append(
                                f"(sel!=4'd{(i%4)*4+j%4} || (q==2'd{quot%4} && r==2'd{rem%4}))"
                            )
                    rtl += "p:assert property(@(posedge clk) " + " && ".join(terms) + "); endmodule"
                elif expr == "ENUM":
                    rtl = (
                        "package a; typedef enum logic [2:0] {L=2,H=5} t; function automatic logic inside_range(input t x); unique case(x) inside [L:H]:return 1'b1; default:return 1'b0; endcase endfunction endpackage "
                        + mod
                        + "wire y=a::inside_range(a::t'(d)); p:assert property (@(posedge clk) y==(d>=2 && d<=5)); endmodule"
                    )
                elif expr == "ENUMSTEP":
                    rtl = (
                        mod
                        + "typedef enum logic [2:0] {A=1,B=5} T; function automatic logic invalid(T sig); logic hit=1'b0; for(int i=0,T t=t.first();i<t.num();i+=1,t=t.next()) begin hit |= (sig === t); end return ~hit; endfunction wire y=invalid(T'(d)); p:assert property (@(posedge clk) y==(d!=1 && d!=5)); endmodule"
                    )
                elif expr.startswith("IMAGE"):
                    rtl = (
                        mod
                        + """localparam Mode="none", N=2, W=3; logic [W-1:0] image [N];
                    initial begin for (int unsigned i=0;i<N;i++) begin case(Mode)
                    "zeros": image[i]={W{1'b0}}; "ones": image[i]={W{1'b1}};
                    "random": image[i]={W{$urandom()}}; default:image[i]={W{1'bx}}; endcase end end
                    wire out; if(Mode=="none") assign out=d[0]; else assign out=image[0][0];
                    p: assert property (@(posedge clk) out==d[0]); endmodule"""
                    )
                    if expr == "IMAGE_BAD":
                        rtl = rtl.replace("out=d[0]", "out=image[0][0]")
                elif expr == "FALL":
                    rtl = "module top(input logic clk, rst); p: assert property (@(negedge rst) !rst); endmodule"
                elif name == "interface connectivity":
                    rtl = "interface bus; logic [2:0] v; endinterface " + rtl
                m = self._fixture(d, rtl)
                if name == "language default not arbitrary storage":
                    m.write_text(m.read_text().replace('kind = "symbolic"', 'kind = "source"'))
                if name.startswith("rate "):
                    m.write_text(
                        m.read_text().replace(
                            'signal = "clk"', 'signal = "clk"\nrate_inputs = ["d"]'
                        )
                    )
                if name.startswith("symbolic net"):
                    m.write_text(
                        m.read_text().replace("[design]", '[design]\nundriven_nets = "symbolic"')
                    )
                for backend, commands in (
                    ("nuxmv-bit", "verify_klive.commands"),
                    ("nuxmv-word", "verify_wl.commands"),
                    ("sby", None),
                ):
                    out = d / backend
                    result = convert_case(m, out, backend)
                    if verdict == "UNSUPPORTED":
                        self.assertEqual(result.status, verdict, result)
                        self.assertEqual([x.name for x in out.iterdir()], ["conversion.json"])
                    else:
                        self.assertEqual(result.status, "OK", result)
                        self.assertEqual(
                            run_nuxmv(out, commands) if commands else run_sby(out), verdict
                        )

    @unittest.skipUnless(have_tools("yosys"), "Yosys required")
    def test_word_division_sat_miter(self):
        import json
        from copy import deepcopy
        from baselines.sby_nuxmv import word_division

        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "gold.v").write_text("""module gold(input [4:0] a,input [3:0] b,output [27:0] y);
            wire [3:0] d=b==0?1:b; wire signed [3:0] sd=d; wire signed [4:0] sa=a;
            wire signed [6:0] sq=sa/sd, sr=sa%sd; wire [6:0] uq=a/d, ur=a%d;
            assign y={sq,sr,uq,ur}; endmodule""")
            (d / "miter.v").write_text(
                "module miter(input [4:0] a,input [3:0] b,output ok); wire [27:0] x,y; gold g(a,b,x); gate h(a,b,y); assign ok=x==y; endmodule"
            )

            def yosys(script):
                r = subprocess.run(
                    [os.environ.get("YOSYS_BIN", "yosys"), "-p", script],
                    cwd=d,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

            yosys("read_verilog gold.v; proc; write_json src.json")
            design = json.loads((d / "src.json").read_text())
            gate = deepcopy(design["modules"]["gold"])
            word_division(gate)
            self.assertFalse(any(c["type"] in ("$div", "$mod") for c in gate["cells"].values()))
            design["modules"]["gate"] = gate
            (d / "design.json").write_text(json.dumps(design))
            yosys(
                "read_json design.json; read_verilog miter.v; prep -flatten -top miter; sat -verify -prove ok 1"
            )

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv"), "formal tools required")
    def test_nonwildcard_case_priority(self):
        for kind, arms, expr in [
            ("case(sel) inside", "[2'd0:2'd1]: y=0; [2'd1:2'd2]: y=1;", "y==(sel==2'd2)"),
            ("casez(sel)", "2'd2: y=1;", "y==(sel==2'd2)"),
            ("casez(sel)", "2'b?1: y=1;", None),
        ]:
            with self.subTest(kind=kind, arms=arms), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d,
                    f"module top(input logic clk,input logic [1:0] sel); logic y; always_comb begin priority {kind} {arms} default: y=0; endcase end p: assert property (@(posedge clk) {expr or 'y'}); endmodule",
                )
                for b, commands in (
                    ("nuxmv-bit", "verify_klive.commands"),
                    ("nuxmv-word", "verify_wl.commands"),
                ):
                    r = convert_case(m, d / b, b)
                    if not expr:
                        self.assertEqual(r.status, "UNSUPPORTED", r)
                    else:
                        self.assertEqual(r.status, "OK", r)
                        self.assertEqual(run_nuxmv(d / b, commands), "PROVED")

    @unittest.skipUnless(have_tools("yosys", "slang"), "formal tools required")
    def test_no_relaxation_of_mutable_initializers_or_unknown_values(self):
        for body, expr in [
            ("initial q=d;", "q"),
            ("initial if(d) q=0;", "q"),
            ("initial assert (0) else $fatal;", "d"),
            ("initial assert (1) q=0;", "q"),
            ("always @(posedge clk) q<=d[0];", "disable iff(q) s_eventually d[1]"),
            ("initial #1 q=0;", "q"),
            ("", "!$past(d)"),
            ("", "$past(d,9)"),
            ("wire floating;", "!$isunknown(floating)"),
            ("", "!$isunknown(d[idx])"),
            ("function automatic logic f(ref logic a); a = !a; return a; endfunction", "f(q)"),
        ]:
            with self.subTest(body=body, expr=expr), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                m = self._fixture(
                    d,
                    f"module top(input logic clk, input logic [1:0] d, input logic [2:0] idx); logic q; {body} p: assert property (@(posedge clk) {expr}); endmodule",
                )
                r = convert_case(m, d / "out", "nuxmv-bit")
                self.assertEqual(r.status, "UNSUPPORTED", r)
                self.assertEqual([x.name for x in (d / "out").iterdir()], ["conversion.json"])

    @unittest.skipUnless(have_tools("ebmc"), "ebmc required")
    def test_ebmc_bdd_sound_and_ic3_fail_closed(self):
        sample = BENCHMARK_ROOT / "Liveness/cases/LIV-000363/vigil.toml"
        with tempfile.TemporaryDirectory(prefix="test_ebmc_") as tmp:
            d = Path(tmp)
            r_ic3 = convert_ebmc(
                sample, d / "ic3", engine="ic3", ebmc=os.environ.get("EBMC_BIN", "ebmc")
            )
            self.assertEqual(r_ic3["status"], "UNSUPPORTED")
            self.assertEqual(r_ic3["reason"], "EBMC_IC3_STATEFUL_LIVENESS")
            r_bdd = convert_ebmc(
                sample, d / "bdd", engine="bdd", ebmc=os.environ.get("EBMC_BIN", "ebmc")
            )
            self.assertEqual(r_bdd["status"], "READY")
            p = subprocess.run(
                [str(d / "bdd/run_ebmc.sh")], text=True, capture_output=True, timeout=30
            )
            self.assertIn("REFUTED", p.stdout)

    @unittest.skipUnless(have_tools("yosys", "slang", "nuXmv", "sby"), "formal tools required")
    def test_real_benchmark_conversion_and_cli_smoke(self):
        ok_targets = [
            BENCHMARK_ROOT / "Liveness/cases/LIV-000001/vigil.toml",
            BENCHMARK_ROOT / "Liveness/cases/LIV-000013/vigil.toml",
            BENCHMARK_ROOT / "Liveness/cases/LIV-000363/vigil.toml",
            BENCHMARK_ROOT / "Hard/cases/H18_pulp_cdc_2phase/vigil.toml",
            BENCHMARK_ROOT / "Hard/cases/H24_pulp_four_phase/vigil.toml",
            BENCHMARK_ROOT / "Hard/cases/H27_zipcpu_divide/vigil.toml",
        ]
        ok_targets.append(BENCHMARK_ROOT / "Liveness/cases/LIV-000364/vigil.toml")
        fail_closed_targets = [
            BENCHMARK_ROOT / "Hard/cases/H14_bedrock_cdc_fifo/vigil.toml",
        ]
        with tempfile.TemporaryDirectory(prefix="test_smoke_") as tmp:
            root = Path(tmp)
            for path in ok_targets:
                m = load_manifest(path)
                for b in ("sby", "nuxmv-bit", "nuxmv-word"):
                    res = convert_case(m, root / b / m.id, b)
                    self.assertEqual(res.status, "OK", f"{m.id} {b}: {res.reason} {res.detail}")
                self.assertEqual(
                    (root / "nuxmv-bit" / m.id / "model/lowered.json").read_bytes(),
                    (root / "nuxmv-word" / m.id / "model/lowered.json").read_bytes(),
                )
            for path in fail_closed_targets:
                m = load_manifest(path)
                out = root / "fail_closed" / m.id
                res = convert_case(m, out, "nuxmv-word")
                self.assertEqual(res.status, "UNSUPPORTED")
                self.assertEqual([p.name for p in out.iterdir()], ["conversion.json"])
            # End-to-end verdict check on LIV-000363 across all 4 engines
            cid = "LIV-000363"
            self.assertEqual(
                run_nuxmv(root / "nuxmv-bit" / cid, "verify_klive.commands"), "DISPROVED"
            )
            self.assertEqual(
                run_nuxmv(root / "nuxmv-bit" / cid, "verify_rlive.commands"), "DISPROVED"
            )
            self.assertEqual(
                run_nuxmv(root / "nuxmv-word" / cid, "verify_wl.commands"), "DISPROVED"
            )
            self.assertEqual(run_sby(root / "sby" / cid), "DISPROVED")
            # CLI entrypoint smoke test
            cli_out = root / "cli_out"
            p = subprocess.run(
                [
                    sys.executable,
                    str(TOOLS_DIR / "convert_baselines.py"),
                    "--case",
                    str(BENCHMARK_ROOT / "Liveness/cases/LIV-000363/vigil.toml"),
                    "--out-dir",
                    str(cli_out),
                    "--backend",
                    "all",
                ],
                text=True,
                capture_output=True,
                timeout=60,
            )
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertTrue((cli_out / "summary.json").is_file())
            rlive = cli_out / "nuxmv-rlive" / cid
            self.assertEqual(
                (rlive / "model/design.aag").read_bytes(),
                (cli_out / "nuxmv-bit" / cid / "model/design.aag").read_bytes(),
            )
            self.assertEqual(run_nuxmv(rlive, "verify_rlive.commands"), "DISPROVED")


if __name__ == "__main__":
    unittest.main()
