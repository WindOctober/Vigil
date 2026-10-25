"""Regression checks for the descriptor-based benchmark interface."""

import importlib.util
import os
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "benchmark/Liveness/tools/check_case.py"
SPEC = importlib.util.spec_from_file_location("benchmark_catalog", SCRIPT)
catalog = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(catalog)


class BenchmarkCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = catalog.load_cases()

    def test_descriptors_are_the_complete_catalog(self):
        paths = list(catalog.CASES.glob("LIV-*/case.json"))
        self.assertEqual(len(self.cases), len(paths))
        self.assertEqual(len({c["case_id"] for c in self.cases}), len(paths))
        self.assertEqual(len({c["semantic_key"] for c in self.cases}), len(paths))

    def test_slang_discovery_uses_explicit_root_or_path(self):
        with patch.dict(os.environ, {"SLANG_ROOT": "/opt/slang"}):
            self.assertEqual(runpy.run_path(str(SCRIPT))["SLANG"], Path("/opt/slang/bin/slang"))
        with patch.dict(os.environ, {"SLANG_ROOT": ""}), patch("shutil.which", return_value="/usr/bin/slang"):
            self.assertEqual(runpy.run_path(str(SCRIPT))["SLANG"], Path("/usr/bin/slang"))

    def test_ambiguous_and_missing_selectors_fail(self):
        for selector in ("NoStarvation_A", "no-such-case"):
            with self.assertRaises(ValueError):
                catalog.select_case(self.cases, selector)

    def test_elaboration_uses_the_full_input_list(self):
        case = {
            "top": "dut",
            "configuration": {"parameters": {"WIDTH": 8}},
            "frontend": {"files": ["syntax.sv"]},
            "inputs": {"files": ["package.sv", "dut.sv"]},
        }
        syntax = catalog.slang_command(case)
        full = catalog.slang_command(case, elaborate=True)
        self.assertIn("--parse-only", syntax)
        self.assertEqual(syntax[-1], "syntax.sv")
        self.assertNotIn("--parse-only", full)
        self.assertIn("WIDTH=8", full)
        self.assertEqual(full[-2:], ["package.sv", "dut.sv"])
        case["frontend"]["top_parameters"] = {}
        self.assertNotIn("WIDTH=8", catalog.slang_command(case, elaborate=True))

    def test_unsafe_paths_and_suppressed_dependencies_fail(self):
        with self.assertRaises(ValueError):
            catalog.source_path("../outside.sv")
        case = {
            "top": "dut", "configuration": {},
            "frontend": {"options": ["--ignore-unknown-modules"]},
            "inputs": {"files": ["dut.sv"]},
        }
        with self.assertRaises(ValueError):
            catalog.slang_command(case, elaborate=True)

    def test_pinned_source_modifications_fail(self):
        catalog.validate_file_hashes()
        with patch.object(Path, "read_bytes", return_value=b"modified"):
            with self.assertRaisesRegex(ValueError, "checksum mismatch"):
                catalog.validate_file_hashes()


if __name__ == "__main__":
    unittest.main()
