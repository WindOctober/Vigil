"""Regression checks for the descriptor-based benchmark interface."""

import importlib.util
import ast
import tomllib
from pathlib import Path
import re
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
        paths = list(catalog.CASES.glob("LIV-*/vigil.toml"))
        self.assertEqual(len(self.cases), len(paths))
        self.assertEqual(len({c["case_id"] for c in self.cases}), len(paths))
        self.assertEqual(len({c["semantic_key"] for c in self.cases}), len(paths))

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

    def test_neuralmc_local_sources_preserve_rtl_and_upstream_pwm_assertions(self):
        for case in self.cases:
            if case["suite"] != "neuralmc":
                continue
            directory = catalog.CASES / case["case_id"]
            config = tomllib.loads((directory / "vigil.toml").read_text())
            self.assertEqual(config["design"]["files"], ["design.sv"])
            local = (directory / "design.sv").read_bytes().decode()
            block = re.search(r"\n  // Vigil property: begin\n.*?  // Vigil property: end\n", local, re.S)
            self.assertIsNotNone(block)
            original = re.search(r"// RTL source: (.+)", block[0])[1]
            self.assertEqual(
                local[:block.start()] + local[block.end():],
                catalog.source_path(original).read_bytes().decode(),
            )
            driver = re.search(r"// Property source: (.+)", block[0])[1]
            if case["top"] == "PWM_TOP":
                tree = ast.parse(catalog.source_path(driver).read_text())
                svspec = next(ast.literal_eval(n.value) for n in tree.body
                              if isinstance(n, ast.Assign)
                              and any(isinstance(t, ast.Name) and t.id == "SVSpec" for t in n.targets))
                self.assertIn(f"liveness_a: assert property {svspec};", block[0])
            elif Path(driver).name in {"1_blink.py", "2_gray.py", "3_gray.py"}:
                self.assertIn("always @(posedge clk or posedge rst)", block[0])
                self.assertIn("(s_eventually always !(rst || reset_seen)) implies", block[0])
            else:
                self.assertIn("equivalence to upstream SVSpec is not established", block[0])
            self.assertNotIn("assume property", block[0])
            self.assertFalse((directory / "bind.sv").exists())

    def test_compact_configuration_resolves_paths_from_its_own_directory(self):
        case = catalog.select_case(self.cases, "LIV-000001")
        command = catalog.slang_command(case, elaborate=True)
        self.assertEqual(command[-1], "cases/LIV-000001/design.sv")
        self.assertNotIn("property_templates.sv", " ".join(command))
        raw = tomllib.loads((catalog.CASES / "LIV-000001/vigil.toml").read_text())
        raw["design"]["files"] = ["../../../../../../outside.sv"]
        with self.assertRaises(ValueError):
            catalog.run_case(raw, catalog.CASES / "LIV-000001")


if __name__ == "__main__":
    unittest.main()
