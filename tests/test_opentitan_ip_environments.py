"""Elaborate the actual OpenTitan IPs, including both upstream monitors."""

import tomllib
import unittest
from pathlib import Path

try:
    from pyslang.driver import Driver
except ImportError:
    Driver = None


CASES = Path(__file__).resolve().parents[1] / "benchmark/Liveness/cases"


@unittest.skipIf(Driver is None, "requires pyslang")
class OpenTitanEnvironmentTests(unittest.TestCase):
    def test_targets_and_assumptions_bind_in_the_selected_dut(self):
        for number in range(404, 411):
            with self.subTest(case=number):
                directory = CASES / f"LIV-{number:06}"
                case = tomllib.loads((directory / "vigil.toml").read_text())
                design = case["design"]
                top = design["top"]
                args = [
                    "slang", "--top", top,
                    *("-D" + d for d in design.get("defines", [])),
                    *("-I" + str(directory / d) for d in design.get("include_dirs", [])),
                    *(str(directory / p) for p in design["files"]),
                ]
                driver = Driver()
                driver.addStandardArgs()
                self.assertTrue(driver.parseCommandLine(" ".join(args)))
                self.assertTrue(driver.processOptions())
                self.assertTrue(driver.parseAllSources())
                compilation = driver.createCompilation()
                root = compilation.getRoot()
                self.assertFalse([d.code for d in compilation.getAllDiagnostics() if d.isError()])
                self.assertEqual([i.name for i in root.topInstances], [top])
                label, = case["verify"]["targets"]
                if number == 404:
                    self.assertEqual(label, "sysrst_ctrl.u_reg.u_wkup_status_cdc.HungHandShake_A")
                    path = label
                elif number <= 406:
                    path = f"sysrst_ctrl.u_reg.u_wkup_status_cdc.u_arb.gen_wr_req.{label}"
                else:
                    path = f"uart.tlul_assert_device.gen_device.{label}"
                for name in [path, f"{top}.tlul_assert_device.gen_device.legalAParam_M",
                             f"{top}.{top}_csr_assert.TlulSourceA_M",
                             f"{top}.{top}_csr_assert.TlulSourceD_M"]:
                    symbol = root.lookupName(name)
                    self.assertIsNotNone(symbol, name)
                    self.assertEqual(symbol.kind.name, "StatementBlock", name)
