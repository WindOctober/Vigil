"""Fail-closed EBMC 6.2 adapter. READY means the sampled-clock projection is exact.

The native SV front end discards event controls when forming the transition
system. Accept a small, checkable fragment: one posedge, known-bit arithmetic,
fully driven observed logic, race-free register updates, and clocked assertions. There
are no observations between edges, and each sequence of sampled inputs can be
extended to a legal four-phase Vigil waveform. Richer RTL needs a different
translation; a successful --show-properties alone is not evidence of fidelity.

For unsupported SVA syntax with a known recurrence equivalent, render an
observer in a private source copy. In particular (FG a -> GF b) is exactly
GF (!a || b), and G (a -> F b) means the pending request clears infinitely
often. No reset, startup step, or fairness assumption is inferred.
"""

from __future__ import annotations

import argparse
from collections.abc import Mapping
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


BENCHMARK = Path(__file__).resolve().parents[2]
ENGINES = ("ic3", "new-ic3", "bdd", "k-induction")
ID = r"[A-Za-z_][A-Za-z_0-9]*"
NUM = r"(?:[1-9][0-9]*'[bdh][0-9a-fA-F]+|[0-9]+)"


class Unsupported(ValueError):
    def __init__(self, code, detail):
        super().__init__(detail)
        self.code = code


def need(ok, code, detail):
    if not ok:
        raise Unsupported(code, str(detail))


def fields(d, allowed):
    need(isinstance(d, Mapping), "INVALID_MANIFEST", "expected a table")
    extra = set(d) - set(allowed.split())
    need(not extra, "UNKNOWN_FIELD", sorted(extra))


def load(source, case_dir):
    if isinstance(source, (str, Path)):
        try:
            import tomllib
        except ImportError as exc:
            raise Unsupported(
                "TOMLLIB_UNAVAILABLE", "Pass a parsed manifest on Python 3.10."
            ) from exc
        path = Path(source).resolve()
        with path.open("rb") as f:
            return tomllib.load(f), path.parent, False
    if not isinstance(source, Mapping):
        source = vars(source)
    if "design" in source:
        m = dict(source)
        path = m.pop("path", None)
        base = case_dir or (Path(path).parent if path else None)
        return m, Path(base) if base is not None else None, False
    # Normalized manifest object (including its resolved source paths).
    fields(
        source,
        "path id suite top files include_dirs defines parameters allow_hierarchical_const undriven_nets input_domain reset_mode resets clocks initialization targets unsupported_requirements",
    )
    d = {
        k: source[k]
        for k in "top files include_dirs defines parameters allow_hierarchical_const undriven_nets input_domain".split()
        if k in source
    }
    return (
        dict(
            version=1,
            design=d,
            verify={"targets": source["targets"]},
            clock=source["clocks"],
            initialization=source.get("initialization", {"kind": "source"}),
            reset=source.get("resets", []),
            reset_mode=source.get("reset_mode", "locked"),
            unsupported_requirements=source.get("unsupported_requirements", []),
        ),
        Path(source["path"]).parent,
        True,
    )


def schedule(m, d):
    need(
        isinstance(m.get("unsupported_requirements", []), list),
        "INVALID_MANIFEST",
        "unsupported_requirements must be a list",
    )
    need(
        not m.get("unsupported_requirements", []),
        "UPSTREAM_REQUIREMENTS",
        m.get("unsupported_requirements"),
    )
    clocks = m["clock"]
    need(isinstance(clocks, list) and clocks, "INVALID_CLOCK", clocks)
    for c in clocks:
        fields(
            c, "signal interval change_phase progress inputs initial_phase rate_inputs rate_edges"
        )
        need("interval" not in c, "CLOCK_INTERVAL", c)
    need(len(clocks) == 1, "MULTI_CLOCK", [c["signal"] for c in clocks])
    c = clocks[0]
    clk = c["signal"]
    need(re.fullmatch(ID, clk), "INVALID_CLOCK", clk)
    for k in ("initial_phase", "change_phase"):
        need(k not in c, "CLOCK_" + k.upper(), c.get(k))
    for k in ("inputs", "rate_inputs"):
        need(c.get(k, []) == [], "CLOCK_" + k.upper(), c.get(k))
    need(c.get("rate_edges", "posedge") == "posedge", "CLOCK_RATE_EDGES", c.get("rate_edges"))
    # With one clock the mandatory global advance already implies progress.
    need(type(c.get("progress", False)) is bool, "INVALID_CLOCK_PROGRESS", c)
    need(m.get("reset_mode", "locked") == "locked", "RESET_MODE", m.get("reset_mode"))
    init = m.get("initialization", {"kind": "source"})
    if init["kind"] == "sequence":
        hold = any(step.get("hold") for step in init.get("steps", []))
        raise Unsupported(
            "INITIALIZATION_HOLD" if hold else "INITIALIZATION_SEQUENCE",
            "The EBMC initial boundary is not the end of the startup protocol.",
        )
    need(
        init["kind"] in ("source", "symbolic"), "INITIALIZATION_" + str(init["kind"]).upper(), init
    )
    fields(init, "kind")
    need(m.get("reset", []) == [], "LOCKED_RESETS", m.get("reset"))
    need(d.get("input_domain", "two_state") == "two_state", "INPUT_DOMAIN", d.get("input_domain"))
    need(
        d.get("undriven_nets", "ieee") in ("ieee", "symbolic"),
        "UNDRIVEN_NET_POLICY",
        d.get("undriven_nets"),
    )
    need(d.get("allow_hierarchical_const", False) is False, "HIERARCHICAL_CONST", d.get("top"))
    return clk, init["kind"]


class SampledModule:
    """Certify an edge-only projection; EBMC's property listing has no clocks."""

    def __init__(self, source, top, clk, kind, *, monitor=False):
        comments = r"/\*.*?\*/|//[^\n]*"
        for comment in re.findall(comments, source, flags=re.S):
            self.check(
                not re.search(
                    r"\b(?:translate_(?:on|off)|full_case|parallel_case|synthesis_off|synthesis_on)\b",
                    comment,
                    re.I,
                ),
                "synthesis directive in RTL comment",
            )
        text = re.sub(comments, " ", source, flags=re.S)
        self.all = re.findall(rf"{NUM}|{ID}|\|->|<=|>=|==|!=|&&|\|\||>>|<<|\+\+|--|\S", text)
        self.pos = 0
        self.clk = clk
        self.ports, self.ranges, self.values = {}, {}, {}
        self.parameter_shape = False
        self.params, self.vars, self.inputs, self.wires = set(), set(), set(), set()
        self.regs, self.inits, self.labels, self.live = set(), set(), set(), set()
        self.assumes, self.fair, self.unnamed, self.block = False, False, False, 0
        self.writers, self.comb_deps, self.reads = {}, {}, set()
        self.write_styles = {}
        self.blocking = False
        self.edits = []
        self.observed = set()
        self.edge_reads = set()
        self.functions = {}
        self.procedural_assertion = False
        self.clock_body = None
        self.monitor = monitor
        self.declarations = []
        self.updates = []
        self.generated = set()
        self.expect("module")
        self.top = self.name()
        self.check(top is None or top == self.top, "unexpected top")
        if self.eat("#"):
            self.expect("(")
            self.parameters(")")
        self.expect("(")
        direction = None
        legacy = set()
        outputs = set()
        if self.peek() not in ("input", "output"):
            while True:
                n = self.name()
                self.check(n not in legacy, "duplicate port")
                legacy.add(n)
                if not self.eat(","):
                    break
        else:
            while True:
                if self.peek() in ("input", "output"):
                    direction = self.pop()
                    dtype = self.dtype()
                    rg = self.width(dtype)
                self.port_decl(self.name(), direction, dtype, rg)
                if not self.eat(","):
                    break
        self.expect(")", ";")
        self.header_end = self.pos
        while not self.eat("endmodule"):
            if self.peek() in ("input", "output"):
                direction = self.pop()
                dtype = self.dtype()
                rg = self.width(dtype)
                while True:
                    n = self.name()
                    self.check(n in legacy, "unknown port declaration")
                    legacy.remove(n)
                    self.port_decl(n, direction, dtype, rg)
                    if direction == "output" and dtype == "":
                        outputs.add(n)
                    if not self.eat(","):
                        break
                self.expect(";")
            elif self.eat("function"):
                self.function()
            elif self.eat("initial"):
                group = self.eat("begin")
                while True:
                    n = self.name()
                    self.check(n in self.vars and n not in self.inits, "invalid initializer")
                    self.expect("=")
                    self.literal()
                    self.expect(";")
                    self.inits.add(n)
                    if not group or self.eat("end"):
                        break
            elif self.peek() in ("parameter", "localparam"):
                self.parameters(";")
            elif self.peek() in ("wire", "reg", "logic", "integer", "bit"):
                dtype = self.dtype()
                rg = self.width(dtype)
                while True:
                    n = self.name()
                    if n in outputs:
                        self.check(rg == self.ranges[n], "output redeclaration width")
                        outputs.remove(n)
                        self.wires.remove(n)
                    else:
                        self.declare(n, rg)
                    (self.wires if dtype == "wire" else self.vars).add(n)
                    if self.eat("="):
                        if dtype == "wire":
                            self.reads = set()
                            self.expr({",", ";"})
                            self.comb_driver(n)
                        else:
                            self.literal()
                            self.inits.add(n)
                    if not self.eat(","):
                        break
                self.expect(";")
            elif self.eat("assign"):
                n = self.name()
                if n not in self.ranges:  # an implicit scalar wire on a continuous-assignment LHS
                    self.declare(n, (0, 0))
                    self.wires.add(n)
                self.expect("=")
                self.reads = set()
                self.expr({";"})
                self.expect(";")
                self.comb_driver(n)
            elif self.peek() in ("always", "always_ff", "always_comb"):
                kw = self.pop()
                self.block += 1
                comb = kw == "always_comb"
                if not comb:
                    self.expect("@")
                    if kw == "always" and self.eat("*"):
                        comb = True
                    else:
                        self.expect("(")
                        if kw == "always" and self.eat("*"):
                            self.expect(")")
                            comb = True
                        else:
                            self.expect("posedge", clk, ")")
                self.reads = set()
                self.written = set()
                body = self.pos
                definite = self.statement(comb, False)
                if comb:
                    self.check(kw == "always_comb" or self.reads, "empty implicit sensitivity")
                    self.check(
                        definite == self.written, "incomplete combinational assignment (latch)"
                    )
                    for n in self.written:
                        self.comb_deps[n] = set(self.reads)
                else:
                    self.regs.update(self.written)
                    self.edge_reads.update(self.reads)
                    if self.written:
                        self.clock_body = (body, self.pos)
            else:
                self.assertion(True)
        self.module_end = self.pos - 1
        if not monitor:
            self.check(self.pos == len(self.all), "extra module or compilation unit")
        self.check(
            not legacy and clk in self.inputs and self.ranges[clk] == (0, 0),
            "unresolved port or clock",
        )
        self.undriven = (self.vars | self.wires) - self.writers.keys()
        self.check(not self.undriven & self.observed, "read of undriven signal")
        self.check(not (self.inits - self.regs), "initializer on combinational storage")
        need(
            kind == "symbolic" or self.regs <= self.inits,
            "LANGUAGE_DEFAULT_STORAGE",
            sorted(self.regs - self.inits),
        )
        edges = {self.writers[n] for n in self.regs}
        self.check(not self.blocking or len(edges) == 1, "cross-process blocking assignment race")
        # A continuous assignment might see old or new data in the active
        # region. Do not feed such a path back into a blocking edge process.
        if self.blocking:
            self.check(not self.procedural_assertion, "procedural assertion with blocking updates")
            tainted = set(self.regs)
            while more := {n for n, deps in self.comb_deps.items() if tainted & deps} - tainted:
                tainted.update(more)
            self.check(
                not self.edge_reads & (tainted - self.regs),
                "combinational feedback into blocking process",
            )
        done = set(self.inputs) | self.regs
        while remaining := set(self.comb_deps) - done:
            ready = {n for n in remaining if self.comb_deps[n] <= done}
            self.check(ready, "combinational feedback or read-before-write")
            done.update(ready)

    @staticmethod
    def check(ok, detail):
        need(ok, "RTL_OUTSIDE_SAMPLED_SUBSET", detail)

    def port_decl(self, n, direction, dtype, rg):
        self.declare(n, rg)
        if direction == "input":
            self.inputs.add(n)
            self.ports[n] = "" if rg == (0, 0) else f"[{rg[0]}:{rg[1]}] "
        else:
            (self.wires if dtype in ("wire", "") else self.vars).add(n)

    def function(self):
        # Pure lookup functions: exhaustive constant case, every leaf assigns
        # the return value, no static locals, external reads, or side effects.
        self.width("")
        name = self.name()
        self.expect(";")
        args = {}
        while self.eat("input"):
            rg = self.width("")
            n = self.name()
            self.check(n not in args, "duplicate formal")
            args[n] = rg
            self.expect(";")
        self.expect("begin")
        if self.eat(":"):
            self.name()
        self.expect("case", "(")
        sel = self.name()
        self.expect(")")
        self.check(sel in args and args[sel][0] - args[sel][1] < 8, "invalid case selector")
        labels = set()
        outer = self.ranges
        self.ranges = args
        old = self.observed
        self.observed = set()

        def arm():
            if self.eat("if"):
                self.expect("(")
                self.expr({")"})
                self.expect(")")
                arm()
                self.expect("else")
                arm()
            else:
                self.expect(name, "=")
                self.expr({";"})
                self.expect(";")

        while not self.eat("endcase"):
            v = self.constant()
            self.check(v not in labels, "duplicate case arm")
            labels.add(v)
            self.expect(":")
            arm()
        self.expect("end", "endfunction")
        self.check(
            labels == set(range(1 << (args[sel][0] - args[sel][1] + 1))),
            "incomplete lookup function",
        )
        self.ranges = outer
        self.observed = old
        self.reads = set()
        self.functions[name] = len(args)

    def declare(self, n, rg):
        self.check(n not in self.ranges and n not in self.values, f"duplicate declaration {n}")
        self.ranges[n] = rg

    def peek(self):
        return self.all[self.pos] if self.pos < len(self.all) else ""

    def pop(self):
        x = self.peek()
        self.check(x, "unexpected end of source")
        self.pos += 1
        return x

    def eat(self, t):
        if self.peek() == t:
            self.pop()
            return True
        return False

    def expect(self, *ts):
        for t in ts:
            self.check(self.eat(t), f'expected {t}, found {self.peek() or "EOF"}')

    def name(self):
        n = self.pop()
        self.check(re.fullmatch(ID, n), f"expected identifier, got {n}")
        return n

    def literal(self):
        n = self.pop()
        self.check(re.fullmatch(NUM, n), f"expected known literal, got {n}")
        return n

    def dtype(self):
        return self.pop() if self.peek() in ("wire", "bit", "logic", "reg", "integer") else ""

    def constant(self, prec=0):
        x = self.pop()
        if x == "(":
            v = self.constant()
            self.expect(")")
        elif x in self.values:
            self.parameter_shape |= bool(self.params)
            v = self.values[x]
        else:
            self.check(x.isdecimal(), "expected decimal constant or resolved parameter")
            v = int(x)
        self.check(0 <= v < 2**31, "constant outside nonnegative signed-int subset")
        while (prio := {"+": 1, "-": 1, "*": 2}.get(self.peek(), 0)) > prec:
            op = self.pop()
            w = self.constant(prio)
            v = v + w if op == "+" else v - w if op == "-" else v * w
            self.check(0 <= v < 2**31, "constant-expression overflow")
        return v

    def parameters(self, end):
        local = None
        while True:
            if self.peek() in ("parameter", "localparam"):
                local = self.pop() == "localparam"
                self.eat("int")
            self.check(local is not None, "expected parameter")
            n = self.name()
            self.check(n not in self.ranges and n not in self.values, "duplicate parameter")
            self.expect("=")
            self.values[n] = self.constant()
            if not local:
                self.params.add(n)
            if not self.eat(","):
                break
        self.expect(end)

    def width(self, dtype):
        if not self.eat("["):
            return (31, 0) if dtype == "integer" else (0, 0)
        hi = self.constant()
        self.expect(":")
        lo = self.constant()
        self.expect("]")
        self.check(hi >= lo, "ascending range")
        return hi, lo

    def expr(self, ends):
        start = self.pos
        while True:
            while self.peek() in ("!", "~", "+", "-"):
                self.pop()
            if self.eat("("):
                self.expr({")"})
                self.expect(")")
            elif self.eat("{"):
                while True:
                    self.expr({",", "}"})
                    if not self.eat(","):
                        break
                self.expect("}")
            else:
                x = self.pop()
                self.check(
                    x != self.clk
                    and (
                        x in self.functions
                        or x in self.ranges
                        or x in self.values
                        or re.fullmatch(NUM, x)
                    ),
                    f"unchecked operand {x}",
                )
                if x in self.functions:
                    self.expect("(")
                    for i in range(self.functions[x]):
                        if i:
                            self.expect(",")
                        self.expr({",", ")"})
                    self.expect(")")
                if x in self.ranges:
                    self.reads.add(x)
                    self.observed.add(x)
                    if self.eat("["):
                        hi = self.constant()
                        lo = self.constant() if self.eat(":") else hi
                        self.expect("]")
                        r = self.ranges[x]
                        self.check(r[0] >= hi >= lo >= r[1], f"out-of-range select on {x}")
            if self.peek() in ends:
                return " ".join(self.all[start : self.pos])
            op = self.pop()
            self.check(
                op in "== != <= >= < > + - * && || & | ^ >> <<".split(), f"unchecked operator {op}"
            )

    def writer(self, n, block):
        self.check(self.writers.setdefault(n, block) == block, f"multiple drivers: {n}")

    def comb_driver(self, n):
        self.check(n in self.vars | self.wires, f"invalid assignment to {n}")
        self.block += 1
        self.writer(n, self.block)
        self.comb_deps[n] = set(self.reads)

    def statement(self, comb, guarded):
        if self.eat("begin"):
            assigned = set()
            while not self.eat("end"):
                assigned.update(self.statement(comb, guarded))
            return assigned
        if self.eat("if"):
            self.expect("(")
            self.expr({")"})
            self.expect(")")
            a = self.statement(comb, True)
            return a & self.statement(comb, True) if self.eat("else") else set()
        if self.eat("case"):
            self.expect("(")
            self.expr({")"})
            self.expect(")")
            arms = []
            default = False
            while not self.eat("endcase"):
                if self.eat("default"):
                    self.check(not default, "duplicate default")
                    default = True
                else:
                    while True:
                        self.expr({",", ":"})
                        if not self.eat(","):
                            break
                self.expect(":")
                arms.append(self.statement(comb, True))
            return set.intersection(*arms) if default else set()
        if self.peek() in self.vars:
            n = self.pop()
            blocking = self.eat("=")
            if not blocking:
                self.expect("<=")
            self.check(not comb or blocking, "nonblocking combinational update")
            self.check(
                self.write_styles.setdefault(n, blocking) == blocking,
                f"mixed blocking/nonblocking writes to {n}",
            )
            self.blocking |= blocking and not comb
            self.writer(n, self.block)
            self.written.add(n)
            self.expr({";"})
            self.expect(";")
            return {n}
        self.check(not comb and not guarded, "conditional or combinational assertion")
        self.procedural_assertion = True
        self.assertion(False)
        return set()

    def latch(self, successor):
        n = f"ebmc_sample_{len(self.generated)}"
        self.check(n not in self.all, "reserved monitor name")
        self.generated.add(n)
        self.declarations.append(f"reg {n}=0;")
        self.updates.append(f"{n} <= {successor(n)};")
        return n

    def assertion(self, at_module):
        start = self.pos
        label = None
        if self.all[self.pos + 1 : self.pos + 2] == [":"]:
            label = self.name()
            self.expect(":")
            self.check(label not in self.labels, "duplicate assertion")
        kw = self.pop()
        self.check(kw in ("assert", "assume"), "expected sampled assertion/assumption")
        self.expect("property", "(")
        if kw == "assume":
            self.assumes = True
        elif label:
            self.labels.add(label)
        else:
            self.unnamed = True
        if at_module:
            self.expect("@", "(", "posedge", self.clk, ")")
        if self.eat("s_eventually"):
            self.expr({")"})
            if kw == "assume":
                self.fair = True
            else:
                self.live.add(label)
            self.expect(")", ";")
            return
        prefix = self.all[self.pos : self.pos + 3]
        if prefix == ["(", "s_eventually", "always"]:
            self.expect(*prefix)
            a = self.expr({")"})
            self.expect(")", "implies", "(")
            if self.eat("("):
                self.expect("always", "s_eventually")
                b = self.expr({")"})
                self.expect(")", "and", "(", "always", "s_eventually")
                c = self.expr({")"})
                self.expect(")", ")")
                # GF b AND GF c: one phase bit, pulse at each completion.
                advance = f"(!({a}) || ({b}))"
                finish = f"(!({a}) || ({c}))"
                q = self.latch(lambda q: f"{q} ? !{finish} : {advance}")
                accept = f"{q} && {finish}"
            else:
                self.expect("always", "s_eventually")
                tail = self.all[self.pos :]
                stop = tail.index(";")
                if "and" in tail[:stop]:
                    self.expect("(")
                    b = self.expr({"and"})
                    self.expect("and", "s_nexttime")
                    c = self.expr({")"})
                    self.expect(")")
                    q = self.latch(lambda _: f"({b}) ? 1'b1 : 1'b0")
                    b = f"{q} && ({c})"
                else:
                    b = self.expr({")"})
                self.expect(")")
                accept = f"!({a}) || ({b})"
        else:
            a = self.expr({")", "|->"})
            if not self.eat("|->"):
                self.expect(")", ";")
                return
            self.expect("s_eventually")
            b = self.expr({")"})
            if a in ("1", "1'b1"):
                accept = b
            else:
                q = self.latch(lambda q: f"({q} || ({a})) && !({b})")
                accept = f"!{q}"
        self.check(
            at_module and label, "temporal normalization requires a named module-level property"
        )
        self.expect(")", ";")
        if kw == "assume":
            self.fair = True
        else:
            self.live.add(label)
        # Register input-dependent recurrence predicates. GF is invariant
        # under a one-sample delay; native BDD is unreliable on GF of IVARs.
        if not self.monitor:
            accept = self.latch(lambda _: f"({accept}) ? 1'b1 : 1'b0")
        self.edits.append(
            (
                start,
                self.pos,
                f"{label}: {kw} property (@(posedge {self.clk}) s_eventually ({accept}));",
            )
        )

    def rendered(self):
        parts = self.all.copy()
        edits = self.edits.copy()
        if self.updates:
            decl = " ".join(self.declarations)
            update = " ".join(self.updates)
            if self.blocking:
                # Sample the pre-edge values before *any* blocking writes in
                # the sole update process. A separate observer would race.
                first, last = self.clock_body
                edits.extend([(first, first, "begin " + update), (last, last, "end")])
            else:
                edits.append(
                    (
                        self.module_end,
                        self.module_end,
                        f"always @(posedge {self.clk}) begin {update} end",
                    )
                )
            edits.append((self.header_end, self.header_end, decl))
        for start, end, sv in sorted(edits, reverse=True):
            parts[start:end] = [sv]
        return " ".join(parts) + "\n"

    def bind(self, dut):
        self.check(
            not self.regs and not self.wires and self.inputs == self.ranges.keys(),
            "expected a passive input-only monitor",
        )
        self.expect("bind", dut.top, self.top)
        inst = self.name()
        self.expect("(")
        seen = set()
        while True:
            self.expect(".")
            pin = self.name()
            self.expect("(")
            sig = self.name()
            self.expect(")")
            self.check(
                pin in self.inputs
                and pin not in seen
                and sig not in dut.undriven
                and dut.ranges.get(sig) == self.ranges[pin],
                "incompatible monitor binding",
            )
            seen.add(pin)
            self.check(
                (pin == self.clk) == (sig == dut.clk), "monitor clock not bound to scheduler clock"
            )
            if not self.eat(","):
                break
        self.expect(")", ";")
        self.check(seen == self.inputs and self.pos == len(self.all), "incomplete or extra bind")
        return inst


def check_states(binary, argfile, folder, timeout, expected, unobserved):
    p = subprocess.run(
        [binary, "-f", str(argfile), "--show-trans"],
        cwd=folder,
        timeout=timeout,
        text=True,
        errors="replace",
        capture_output=True,
    )
    listing = re.search(
        r"^State variables:\s*(.*?)^Initial state constraints:", p.stdout, re.M | re.S
    )
    need(p.returncode == 0 and listing, "EBMC_TRANSITION_PROBE", p.stderr or p.stdout[-800:])
    actual = set(listing[1].split())
    need(
        actual - unobserved == expected,
        "EBMC_STATE_MISMATCH",
        {"missing": sorted(expected - actual), "extra": sorted(actual - expected - unobserved)},
    )


def probe(binary, args, folder, timeout):
    try:
        p = subprocess.run(
            [binary, "-f", str(args), "--show-properties"],
            cwd=folder,
            text=True,
            errors="replace",
            capture_output=True,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {"ok": False, "detail": str(exc), "properties": []}
    text = p.stdout + "\n" + p.stderr
    ids = re.findall(r"^([\w.$\[\]-]+\.[\w.$\[\]-]+): ", p.stdout, flags=re.M)
    return {
        "ok": p.returncode == 0
        and all(
            re.fullmatch(r"(?:file .* line \d+: )?Making [\w.$]+ a wire", line)
            for line in p.stderr.splitlines()
            if line.strip()
        )
        and "EBMC version 6.2 " in text,
        "returncode": p.returncode,
        "properties": ids,
        "detail": text[-4000:],
    }


def publish(path, text, executable=False):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as f:
        f.write(text)
        tmp = Path(f.name)
    if executable:
        tmp.chmod(0o700)
    tmp.replace(path)


def convert_ebmc(
    manifest, out_dir, target=None, *, case_dir=None, engine="bdd", ebmc="ebmc", timeout=10
):
    """Accept a TOML path, raw manifest (+ case_dir), or resolved Manifest object."""
    out = Path(out_dir).resolve()
    if out.is_relative_to(BENCHMARK):
        raise ValueError("out_dir must be outside Vigil/benchmark")
    out.mkdir(parents=True, exist_ok=True)
    if os.sep in str(ebmc):
        ebmc = str(Path(ebmc).resolve())
    result = dict(
        status="UNSUPPORTED", reason=None, detail="", target=target, requires_wrapper=False
    )
    artifacts = ("args.f", "run_ebmc.sh", "ebmc_top.sv", "ebmc_sampled_0.sv", "ebmc_sampled_1.sv")
    for n in artifacts:
        # Only replace/remove our own artifacts, in a dedicated output directory.
        if (out / n).exists() and not (out / "conversion.json").is_file():
            raise ValueError(f"not an adapter output directory: {out}")
    try:
        m, base, resolved = load(manifest, case_dir)
        d = m["design"]
        v = m["verify"]
        fields(
            m,
            "version suite design verify unsupported_requirements reset_mode reset clock initialization",
        )
        fields(
            d,
            "top files include_dirs defines parameters allow_hierarchical_const input_domain undriven_nets",
        )
        fields(v, "targets")
        need(type(m["version"]) is int and m["version"] == 1, "INVALID_VERSION", m["version"])
        top = d["top"]
        need(re.fullmatch(ID, top), "INVALID_TOP", top)
        targets = v["targets"]
        need(
            targets == "all"
            or isinstance(targets, list)
            and targets
            and all(isinstance(n, str) and n for n in targets)
            and len(targets) == len(set(targets)),
            "INVALID_TARGETS",
            targets,
        )
        requested = targets if target is None else [target]
        result["target"] = target if target is not None else targets
        need(target is None or targets == "all" or target in targets, "TARGET_NOT_SELECTED", target)
        need(engine in ENGINES, "UNKNOWN_ENGINE", engine)

        def paths(key, directory=False):
            seq = d.get(key, [])
            need(isinstance(seq, (list, tuple)), "INVALID_PATH_LIST", key)
            ans = []
            for s in seq:
                p = Path(s)
                need(str(s) and (resolved or not p.is_absolute()), "INVALID_PATH", s)
                need(p.is_absolute() or base is not None, "MISSING_CASE_DIR", s)
                p = (p if p.is_absolute() else base / p).resolve()
                need(p.is_dir() if directory else p.is_file(), "MISSING_PATH", p)
                ans.append(p)
            return ans

        files = paths("files")
        need(files, "EMPTY_SOURCE_LIST", top)
        inc = paths("include_dirs", True)
        defines = d.get("defines", [])
        need(
            isinstance(defines, list)
            and all(re.fullmatch(ID + r"(?:=[^\s]+)?", x) for x in defines),
            "INVALID_DEFINES",
            defines,
        )
        params = d.get("parameters", {})
        need(isinstance(params, Mapping), "INVALID_PARAMETERS", params)
        result["requires_wrapper"] = bool(
            params
            or m.get("reset")
            or m.get("reset_mode", "locked") != "locked"
            or m.get("initialization", {}).get("kind") in ("reset", "sequence")
            or len(m["clock"]) != 1
            or any(
                c.get("interval")
                or c.get("inputs")
                or c.get("rate_inputs")
                or "initial_phase" in c
                or "change_phase" in c
                for c in m["clock"]
            )
        )
        args = [
            "--systemverilog",
            "--top " + top,
            *["-I " + str(p) for p in inc],
            *["-D " + x for x in defines],
            *map(str, files),
        ]
        need(
            not any("\n" in a or "\r" in a for a in [*args, str(out)]),
            "UNSAFE_ARGUMENT",
            "newline in path",
        )
        with tempfile.TemporaryDirectory(dir=out) as temp:
            stage = Path(temp)
            argfile = stage / "args.f"
            argfile.write_text("\n".join(args) + "\n")
            info = result["ebmc_probe"] = probe(ebmc, argfile, stage, timeout)
            info["scope"] = "source without parameter overrides" if params else "source"
            clk, kind = schedule(m, d)
            texts = [f.read_text() for f in files]
            for text in texts:
                clean = re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)
                need(
                    not re.search(
                        r"@\s*\([^()]*\b(?:pos|neg)edge\b[^()]*\b(?:pos|neg)edge\b", clean
                    ),
                    "EBMC_ASYNC_EVENT_DISCARDED",
                    "EBMC drops inter-edge events",
                )
            need(info["ok"] or params, "EBMC_FRONTEND", info["detail"])
            need(len(files) <= 2, "RTL_OUTSIDE_SAMPLED_SUBSET", "uncertified hierarchy")
            for text in texts:
                clean = re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.S)
                need(
                    len(re.findall(r"\bmodule\b", clean)) == 1,
                    "EBMC_UNCERTIFIED_HIERARCHY",
                    "RTL instance clocks, active-region races and drivers not certified",
                )
            mod = SampledModule(texts[0], top, clk, kind)
            units = [(top, mod)]
            if len(files) == 2:
                mon = SampledModule(texts[1], None, clk, kind, monitor=True)
                units.append((top + "." + mon.bind(mod), mon))
                need(not (mon.generated and mod.blocking), "EBMC_MONITOR_SAMPLING_RACE", mon.top)
            qualified = {scope + "." + n for scope, u in units for n in u.labels}
            if requested == "all":
                need(
                    not any(u.unnamed for _, u in units),
                    "ASSERTION_NOT_RESOLVED",
                    "unnamed property",
                )
                names = [n for _, u in units for n in u.labels]
                need(len(names) == len(set(names)), "DUPLICATE_ASSERTION", names)
                requested = sorted(qualified)
            selected = []
            for n in requested:
                hits = [
                    q for q in qualified if q == n or ("." not in n and q.rsplit(".", 1)[1] == n)
                ]
                need(len(hits) == 1, "ASSERTION_NOT_RESOLVED", n)
                selected += hits
            need(selected and len(set(selected)) == len(selected), "DUPLICATE_ASSERTION", selected)
            need(
                engine == "bdd" or not any(u.assumes for _, u in units),
                "EBMC_ASSUMPTIONS_ENGINE",
                engine,
            )
            live = {scope + "." + n for scope, u in units for n in u.live if n}
            need(
                not any(u.fair for _, u in units) or set(selected) <= live,
                "EBMC_SAFETY_WITH_FAIRNESS",
                "EBMC does not translate recurrence assumptions for a safety target.",
            )
            stateful_live = bool(live.intersection(selected)) and any(
                u.regs or u.generated for _, u in units
            )
            copies = {}
            for idx, (_, unit) in enumerate(units):
                if unit.edits:
                    name = f"ebmc_sampled_{idx}.sv"
                    copies[name] = unit.rendered()
                    (stage / name).write_text(copies[name])
                    args[args.index(str(files[idx]))] = name
            prefix = ""
            # EBMC 6.2 IC3 (old and new) refutes GF(counter==1) even for a
            # free-running four-bit initialized counter. BDD proves it.
            need(
                not (engine in ("ic3", "new-ic3") and stateful_live),
                "EBMC_IC3_STATEFUL_LIVENESS",
                "Unsound IC3 liveness-to-safety verdict observed in EBMC 6.2; select bdd.",
            )
            wrapper = None
            if params:
                need(
                    not mod.parameter_shape and len(units) == 1, "PARAMETER_DEPENDENT_SHAPE", params
                )
                need(
                    set(params) <= mod.params
                    and all(
                        type(x) in (str, int) and re.fullmatch(NUM, str(x)) for x in params.values()
                    ),
                    "PARAMETER_EXPRESSION",
                    params,
                )
                wtop = "ebmc_top" if top != "ebmc_top" else "ebmc_wrapper"
                ports = ", ".join("input " + w + n for n, w in mod.ports.items())
                overrides = ", ".join(f".{k}({v})" for k, v in params.items())
                binds = ", ".join(f".{n}({n})" for n in mod.ports)
                wrapper = (
                    f"module {wtop}({ports});\n  {top} #({overrides}) dut ({binds});\nendmodule\n"
                )
                (stage / "ebmc_top.sv").write_text(wrapper)
                prefix = wtop + ".dut."
                args[1] = "--top " + wtop
                args.append("ebmc_top.sv")
            argfile.write_text("\n".join(args) + "\n")
            if copies or params:
                info = result["ebmc_probe"] = probe(ebmc, argfile, stage, timeout)
                info["scope"] = "certified sampled model"
                need(info["ok"], "EBMC_SAMPLED_FRONTEND", info["detail"])
            expected = {
                (prefix.rstrip(".") if prefix else scope) + "." + n
                for scope, u in units
                for n in u.regs | u.generated
            }
            unobserved = {
                (prefix.rstrip(".") if prefix else scope) + "." + n
                for scope, u in units
                for n in u.undriven
            }
            check_states(ebmc, argfile, stage, timeout, expected, unobserved)
            result["unobserved_undriven"] = sorted(unobserved)
            ids = []
            for selected_id in selected:
                scope, name = selected_id.rsplit(".", 1)
                dest = prefix.rstrip(".") if prefix else scope
                # EBMC numbers anonymous procedural blocks in top-level assertion IDs.
                matches = [
                    p
                    for p in info["properties"]
                    if re.fullmatch(re.escape(dest) + r"(?:\.\d+)*\." + re.escape(name), p)
                ]
                need(len(matches) == 1, "EBMC_PROPERTY_NOT_UNIQUE", selected_id)
                ids += matches
            result["normalized_sources"] = list(copies)
            args[2:2] = ["--property " + p for p in ids]
            result.update(
                status="READY",
                reason=None,
                detail="single-clock sampled RTL; all observed operands driven and known",
                property_ids=ids,
                engine=engine,
            )
        for idx in range(2):
            name = f"ebmc_sampled_{idx}.sv"
            if name in copies:
                publish(out / name, copies[name])
            else:
                (out / name).unlink(missing_ok=True)
        if wrapper:
            publish(out / "ebmc_top.sv", wrapper)
        else:
            (out / "ebmc_top.sv").unlink(missing_ok=True)
        publish(out / "args.f", "\n".join(args) + "\n")
        has_fair = any(u.fair for _, u in units)
        ebmc_flags = (
            " --liveness-to-safety --" + engine
            if (engine != "bdd" or has_fair)
            else " --bdd"
        )
        publish(
            out / "run_ebmc.sh",
            '#!/bin/sh\nset -eu\ncd -- "$(dirname -- "$0")"\nexec '
            + shlex.quote(str(ebmc))
            + " -f args.f"
            + ebmc_flags
            + "\n",
            True,
        )
    except (
        KeyError,
        IndexError,
        TypeError,
        AttributeError,
        ValueError,
        OSError,
        RecursionError,
        subprocess.TimeoutExpired,
    ) as exc:
        result.update(
            status="UNSUPPORTED", reason=getattr(exc, "code", "INVALID_MANIFEST"), detail=str(exc)
        )
        for n in artifacts:
            (out / n).unlink(missing_ok=True)
    publish(out / "conversion.json", json.dumps(result, indent=2, default=str) + "\n")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("out_dir", type=Path)
    cli.add_argument("--target")
    cli.add_argument("--engine", choices=ENGINES, default="bdd")
    cfg = cli.parse_args()
    r = convert_ebmc(**vars(cfg))
    print(json.dumps(r, indent=2))
    raise SystemExit(r["status"] != "READY")
