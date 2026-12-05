"""Preserve the selected upstream Tcl property contracts during migration."""

import json
import tomllib
from pathlib import Path
import re
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1] / "benchmark/Liveness"
BEDROCK = ROOT / "bedrock-rtl"
CASES = [*range(225, 229), *range(242, 246), *range(286, 290), *range(299, 309)]


def tokens(expression):
    return re.sub(r"\s+", "", expression.replace("\\\n", ""))


class BedrockEnvironmentTests(unittest.TestCase):
    def test_translated_properties_preserve_roles_guards_and_expressions(self):
        for environment in sorted((BEDROCK / "normalized").glob("*.sv")):
            with self.subTest(environment=environment.name):
                text = environment.read_text()
                relative = re.search(r"// Source: ([^,\s]+)", text)[1].rstrip(".")
                source = (BEDROCK / relative).read_text()
                original = {
                    name: (role, tokens(expression))
                    for role, name, expression in re.findall(
                        r"\b(assume|assert) -name (\w+)\s*\{([^}]+)\}", source
                    )
                }
                # This prefix-sensitive constraint is split between the case
                # startup sequence and the released running sample premise.
                original.pop("deassert_rst", None)
                translated = {
                    name: (role, tokens(expression))
                    for name, role, expression in re.findall(
                        r"(\w+):\s*(assume|assert) property\s*"
                        r"\(@\(posedge clk\)\s*(.*?)\);", text, re.S
                    )
                }
                self.assertEqual(translated.pop("ResetReleased"), ("assume", "!rst"))
                self.assertEqual(translated, original)
                # In particular, reset checks must remain active during reset.
                self.assertNotIn("disable iff", re.sub(r"//[^\n]*", "", text))

    def test_startup_constraints_follow_the_upstream_reset_protocol(self):
        for number in CASES:
            path = ROOT / "cases" / f"LIV-{number:06d}" / "vigil.toml"
            case = tomllib.loads(path.read_text())
            with self.subTest(case=path.parent.name):
                design = case["design"]
                environment = f"../../bedrock-rtl/normalized/{design['top']}.sv"
                self.assertIn(environment, design["files"])
                unresolved = " ".join(case.get("unsupported_requirements", []))
                self.assertNotIn("startup", unresolved)
                startup = case["initialization"]
                self.assertEqual(startup["kind"], "sequence")
                self.assertEqual(startup["uninitialized"], "symbolic_bits")
                steps = startup["steps"]
                self.assertEqual(steps[-1]["assume"], "clk == 0 && rst == 0")
                reset_samples = [s for s in steps if s["assume"].startswith("clk == 1")]
                credit = "push_credit" in design["top"]
                counter = design["top"] == "br_credit_counter"
                # Credit Tcl has reset-stage initialization AND a bounded
                # first formal reset cycle; ordinary reset needs one edge.
                # LIV-000302's registered RAM read path has an explicit three-edge prefix.
                expected = 3 if number == 302 else (2 if credit or counter else 1)
                self.assertEqual(len(reset_samples), expected)
                for step, following in zip(steps, steps[1:]):
                    self.assertIn("rst == 1", step["assume"])
                    if counter:
                        self.assertIn("initial_value <= MaxValue", step["assume"])
                    if credit:
                        self.assertIn("credit_initial_push <= MaxCredit", step["assume"])
                        # The RAM output can change at the edge. The upstream
                        # assumption samples it before a rising edge, not after.
                        is_internal = design["top"] == "br_fifo_flops_push_credit"
                        sampled = following["assume"].startswith("clk == 1") and step["assume"].startswith("clk == 0")
                        self.assertEqual("ram_rd_data_valid == 0" in step["assume"],
                                         not is_internal or sampled)
                    if "fifo" in design["top"]:
                        self.assertIn("push_valid == 0", step["assume"])
                if credit:
                    self.assertEqual(steps[3]["hold"], ["credit_initial_push"])
                if design["top"].startswith("br_fifo_flops"):
                    self.assertNotIn("br_ram_invariant.tcl", unresolved)
                if 225 <= number <= 228:
                    self.assertEqual(case["verify"]["targets"], ["no_deadlock_a"])
                    # The standard task retains the existing assumption; do not
                    # import the special task's assumption/target disable commands.
                    sources = "\n".join((path.parent / name).read_text() for name in design["files"])
                    self.assertIn("`BR_ASSUME(req_hold_until_grant_a,", sources)

    def test_formal_data_filegroups_are_retained(self):
        manifest = json.loads((ROOT / "manifests/bedrock-formal-configs.json").read_text())

        def dependencies(value):
            if isinstance(value, dict):
                yield from value.get("data", [])
                for child in value.values():
                    yield from dependencies(child)
            elif isinstance(value, list):
                for child in value:
                    yield from dependencies(child)

        retained = set(json.loads((ROOT / "source-closure.lock.json").read_text())
                       ["suites"]["bedrock-rtl"]["retained_files"])
        for label in set(dependencies(manifest)):
            package, name = label.removeprefix("//").split(":")
            build = (BEDROCK / "upstream" / package / "BUILD.bazel").read_text()
            group = next(block for block in re.findall(r"filegroup\((.*?)\n\)", build, re.S)
                         if re.search(r'name\s*=\s*"' + re.escape(name) + '"', block))
            files = re.search(r"srcs\s*=\s*\[([^]]*)\]", group)[1]
            for filename in re.findall(r'"([^"]+)"', files):
                relative = f"{package}/{filename}"
                self.assertIn(relative, retained)
                self.assertTrue((BEDROCK / "upstream" / relative).is_file(), relative)

    def test_upstream_ram_script_roles_and_disable_scope(self):
        # Execute the original Tcl with only its Jasper commands observed.
        # This is not a Tcl parser or a replacement formal implementation.
        script = BEDROCK / "upstream/fifo/fpv/br_ram_invariant.tcl"
        for credit in [False, True]:
            setup = r"""
proc get_design_info {args} {
    return {Depth 6 Width 6 EnableBypass 1'b0 RegisterPopOutputs 1'b0
        FlopRamDepthTiles 2 FlopRamWidthTiles 2 FlopRamAddressDepthStages 0
        FlopRamReadDataDepthStages 0 FlopRamReadDataWidthStages 0}
}
proc assume {args} { puts "ASSUME|[lindex $args 1]|[lindex $args 2]" }
proc assert {args} { puts "ASSERT|[lindex $args 1]|[lindex $args 2]" }
"""
            if credit:
                setup += 'set RamInvariantDisable {rst || push_sender_in_reset}\n'
            output = subprocess.run(["tclsh"], input=setup + f"source {{{script}}}\n",
                                    text=True, capture_output=True, check=True)
            self.assertEqual(output.stderr, "")
            rows = [line.split("|", 2) for line in output.stdout.splitlines()]
            assumptions = [expr for role, _, expr in rows if role == "ASSUME"]
            self.assertEqual(len(assumptions), 4)
            for expression in assumptions:
                self.assertTrue(expression.startswith("$fell(rst) |-> "))
                self.assertTrue(expression.endswith(".mem == '0"))
            assertions = [expr for role, _, expr in rows if role == "ASSERT"]
            self.assertEqual(len(assertions), 1)
            guard = "rst || push_sender_in_reset" if credit else "rst"
            self.assertTrue(assertions[0].startswith(f"!({guard}) |-> $countones("))
            self.assertTrue(assertions[0].endswith("<= 2"))
            # No reset assumption is guarded by the sender-reset disable.
            self.assertNotIn("push_sender_in_reset", " ".join(assumptions))


if __name__ == "__main__":
    unittest.main()
