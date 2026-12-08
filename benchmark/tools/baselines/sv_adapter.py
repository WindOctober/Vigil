"""Slang CST adapter. One Vigil boundary transition uses two global ticks:
settled (sample SVA), then active (new inputs, old storage, commit RTL).
There is no synthetic first edge, including for initially active async resets.
"""

from __future__ import annotations

from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess

from .manifest import BENCHMARK, Manifest

ID = r"[A-Za-z_][A-Za-z_0-9$]*"
PREFIX = "__vigil_"


class Unsupported(ValueError):
    def __init__(self, reason: str, detail: str):
        super().__init__(detail)
        self.reason, self.detail = reason, detail


def need(ok, reason, detail):
    if not ok:
        raise Unsupported(reason, str(detail))


def run(args, cwd, reason):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=120)
    need(not p.returncode, reason, (p.stdout[-1400:] + "\n" + p.stderr[-2300:]).strip())
    return p.stdout


def nodes(n):
    if isinstance(n, dict):
        yield n
        for k, v in n.items():
            if k != "kind":
                yield from nodes(v)
    elif isinstance(n, list):
        for v in n:
            yield from nodes(v)


def text(n):
    if isinstance(n, dict):
        return " ".join(text(v) for k, v in n.items() if k != "kind")
    if isinstance(n, list):
        return " ".join(map(text, n))
    return str(n)


def render_clean(n):
    """Render non-module CST nodes (e.g. packages) while stripping unique/priority case qualifiers."""
    if isinstance(n, list):
        return " ".join(map(render_clean, n))
    if not isinstance(n, dict):
        return str(n)
    if n.get("kind") == "AttributeInstance":
        return ""
    if n.get("kind") == "CaseStatement":
        return " ".join(
            render_clean(v) for k, v in n.items() if k not in ("kind", "uniqueOrPriority")
        )
    return " ".join(render_clean(v) for k, v in n.items() if k != "kind")


def render_package(pkg, adapter):
    """Specialize pure package enum classifiers, including holes in enum ranges."""
    enums = {
        d["name"]: d["type"]
        for d in pkg.get("members", [])
        if d["kind"] == "TypedefDeclaration" and d["type"]["kind"] == "EnumType"
    }
    replacements = {}
    for fn in pkg.get("members", []):
        if fn["kind"] != "FunctionDeclaration" or len(fn.get("items", [])) != 1:
            continue
        proto, case = fn["prototype"], fn["items"][0]
        ports = proto.get("portList", {}).get("ports", [])
        if (
            case.get("matchesOrInside") != "inside"
            or case.get("caseKeyword") != "case"
            or proto.get("lifetime") != "automatic"
            or norm(proto["returnType"]) != "logic"
            or len(ports) != 1
            or ports[0].get("direction", "input") != "input"
        ):
            continue
        port = ports[0]
        dtype = norm(port.get("dataType", {}))
        arg = norm(port["declarator"])
        ty = enums.get(dtype, {})
        width = re.fullmatch(r"logic \[ ([0-9]+) : 0 \]", norm(ty.get("baseType", {})))
        if (
            not width
            or int(width[1]) > 7
            or norm(case["expr"]) != arg
            or set(port["declarator"]) != {"kind", "name"}
        ):
            continue
        labels = {
            x["name"]
            for x in ty["members"]
            if isinstance(x, dict)
            and set(x) <= {"kind", "name", "initializer"}
            and (
                "initializer" not in x
                or x["initializer"]["expr"]["kind"]
                in ("IntegerVectorExpression", "IntegerLiteralExpression")
                and not XZ.search(norm(x))
            )
        }
        if len(labels) != sum(isinstance(x, dict) for x in ty["members"]):
            continue
        fallback = None
        ok = True
        for item in case["items"]:
            ret = item["clause"]
            if ret["kind"] == "SequentialBlockStatement" and len(ret.get("items", [])) == 1:
                ret = ret["items"][0]
            if ret["kind"] != "ReturnStatement" or norm(ret["returnValue"]) not in (
                "1 'b 0",
                "1 'b 1",
            ):
                ok = False
                break
            if item["kind"] == "DefaultCaseItem":
                fallback = norm(ret["returnValue"])
                continue
            for e in item["expressions"]:
                if not isinstance(e, dict):
                    continue
                bounds = (
                    [e["left"], e["right"]]
                    if e["kind"] == "ValueRangeExpression" and e.get("op") == ":"
                    else [e]
                )
                ok &= all(x["kind"] == "IdentifierName" and norm(x) in labels for x in bounds)
        if not ok or fallback is None:
            continue
        name = norm(proto["name"])
        tag = PREFIX + "class_" + name
        original = deepcopy(fn)
        original["prototype"]["name"]["identifier"] = tag
        ncodes = 2 ** (1 + int(width[1]))
        replacements[id(fn)] = (
            render_clean(original) + f"\nfunction automatic logic [{ncodes-1}:0] {tag}tab(); "
            f"for (int i=0;i<{ncodes};i++) {tag}tab[i]={tag}({dtype}'(i)); endfunction "
            f"localparam logic [{ncodes-1}:0] {tag}bits={tag}tab(); "
            f"{norm(proto)}; if(((^{arg}) === 1'b0) || ((^{arg}) === 1'b1)) return {tag}bits[{arg}]; "
            f"return {fallback}; endfunction"
        )
        adapter.certified_cases.add(id(case))
    return " ".join(
        " ".join(replacements.get(id(v), render_clean(v)) for v in x)
        if k == "members"
        else render_clean(x)
        for k, x in pkg.items()
        if k != "kind"
    )


def norm(n):
    return " ".join(text(n).split())


QUERY = {
    "$clog2",
    "$bits",
    "$signed",
    "$unsigned",
    "$size",
    "$left",
    "$right",
    "$high",
    "$low",
    "$dimensions",
}
BIT_QUERY = {"$onehot", "$onehot0", "$countones", "$isunknown"}
XZ = re.compile(r"'\s*(?:[xXzZ]|[sS]?[bodhBODH]\s*[\da-fA-F_]*[xzXZ?])")


def atom(n):
    s = norm(n)
    need(not any(x["kind"] == "InvocationExpression" for x in nodes(n)), "sampled_function", s)
    need(
        re.fullmatch(r"[\w\s'&|!~(){}\[\]?:,^<>=+*/%.-]+", s)
        and not re.search(
            r"\b(always|s_eventually|s_nexttime|until|s_until|strong|weak|and|or|implies|throughout)\b|\|->|\|=>|\+\+|--|(?<![=<>!])=(?!=)",
            s,
        ),
        "unsupported_expression",
        s,
    )
    return s


def passive_action(action, functions=None):
    if any(
        n.get("kind") == "SystemName" and norm(n) == "$fatal"
        for n in nodes(action.get("statement", {}))
    ):
        return False  # Vigil permits fatal diagnostics only on the failure branch.
    if functions is not None:

        def pure(x):
            if x["kind"] in (
                "StringLiteralExpression",
                "IntegerLiteralExpression",
                "IntegerVectorExpression",
                "UnbasedUnsizedLiteralExpression",
            ):
                return True
            if x["kind"] == "IdentifierName":
                return norm(x) not in functions
            if x["kind"] == "SystemName":
                return norm(x) == "$time"
            if x["kind"] == "ScopedName" and x["separator"] == ".":
                return pure(x["left"]) and pure(x["right"])
            if x["kind"] == "ConcatenationExpression":
                return all(pure(v) for v in x["expressions"] if isinstance(v, dict))
            if x["kind"] == "IdentifierSelectName":
                return x["identifier"] not in functions and all(
                    sel["kind"] == "ElementSelect"
                    and sel["selector"]["kind"] == "BitSelect"
                    and pure(sel["selector"]["expr"])
                    for sel in x["selectors"]
                )
            if x["kind"] == "InvocationExpression" and norm(x["left"]) == "$sformatf":
                return args_pure(x)
            return False

        def args_pure(x):
            return all(
                p == ","
                or isinstance(p, dict)
                and p["kind"] == "OrderedArgument"
                and pure(unwrap(p["expr"]))
                for p in x.get("arguments", {}).get("parameters", [])
            )

        def diagnostic(st):
            k = st["kind"]
            if k == "EmptyStatement":
                return True
            if k == "SequentialBlockStatement":
                return all(diagnostic(i) for i in st.get("items", []))
            if k != "ExpressionStatement":
                return False
            x = st["expr"]
            if norm(x.get("left", x)) == "$stop":
                return x["kind"] in ("SystemName", "InvocationExpression") and not x.get(
                    "arguments", {}
                ).get("parameters")
            return (
                x["kind"] in ("SystemName", "InvocationExpression")
                and norm(x.get("left", x)) in ("$error", "$fatal", "$warning", "$info", "$display")
                and args_pure(x)
            )

        if action.get("kind") == "ActionBlock" and all(
            diagnostic(st)
            for st in (
                action.get("statement", {"kind": "EmptyStatement"}),
                action.get("elseClause", {}).get("clause", {"kind": "EmptyStatement"}),
            )
        ):
            return True

    # Diagnostic-only macro failure actions; never discard calls with side effects.
    diag = {"$error", "$fatal", "$warning", "$info", "$display", "$sformatf", "$time"}
    return action.get("kind") == "ActionBlock" and all(
        n["kind"]
        in {
            "ActionBlock",
            "ElseClause",
            "SequentialBlockStatement",
            "EmptyStatement",
            "ExpressionStatement",
            "InvocationExpression",
            "SystemName",
            "ArgumentList",
            "OrderedArgument",
            "SimplePropertyExpr",
            "SimpleSequenceExpr",
            "IntegerLiteralExpression",
            "StringLiteralExpression",
        }
        and (n["kind"] != "SystemName" or norm(n) in diag)
        for n in nodes(action)
    )


def initial_failure_action(action: dict) -> bool:
    """The caller separately proves that the failure clause cannot execute."""
    success = action.get("statement", {})
    if success and success.get("kind") != "EmptyStatement":
        return False

    def diagnostic(st):
        if st["kind"] == "SequentialBlockStatement":
            return all(diagnostic(x) for x in st.get("items", []))
        if st["kind"] == "EmptyStatement":
            return True
        if st["kind"] != "ExpressionStatement":
            return False
        e = st["expr"]
        return e["kind"] in ("InvocationExpression", "SystemName") and norm(e.get("left", e)) in {
            "$fatal",
            "$error",
            "$warning",
            "$info",
            "$display",
            "$stop",
        }

    return "elseClause" not in action or diagnostic(action["elseClause"]["clause"])


def unwrap(n):
    while n["kind"] in (
        "ParenthesizedPropertyExpr",
        "ParenthesizedSequenceExpr",
        "SimplePropertyExpr",
        "SimpleSequenceExpr",
    ):
        need(set(n) <= {"kind", "openParen", "closeParen", "expr"}, "sequence_modifier", norm(n))
        n = n["expr"]
    return n


def temporal(n, atom=atom, after_tick=None):
    """Return (monitor kind, trigger, satisfaction). Bare sequences bind weakly."""
    n = unwrap(n)
    k = n["kind"]
    after_tick = after_tick or atom

    def unary(x, op):
        x = unwrap(x)
        need(x.get("op") == op and set(x) == {"kind", "op", "expr"}, "temporal_pattern", norm(x))
        return x["expr"]

    if k == "ImpliesPropertyExpr":
        p = atom(unwrap(unary(unary(n["left"], "s_eventually"), "always")))

        def gf(x):
            return unwrap(unary(unary(x, "always"), "s_eventually"))

        r = unwrap(n["right"])
        if r["kind"] == "AndPropertyExpr":
            return (
                "gfpair",
                f'!({p}) || ({atom(gf(r["left"]))})',
                f'!({p}) || ({atom(gf(r["right"]))})',
            )
        q = gf(r)
        if q["kind"] == "AndPropertyExpr":
            a = atom(unwrap(q["left"]))
            tail = unwrap(q["right"])
            if tail.get("op") == "s_eventually":
                b = atom(unwrap(unary(tail, "s_eventually")))
                return "gfpair", f"!({p}) || ({a})", f"!({p}) || ({b})"
            return "gfnext", a, atom(unwrap(unary(tail, "s_nexttime"))), f"!({p})"
        q = atom(q)
        return "gf", "1'b1", f"(!({p}) || ({q}))"
    a = "1'b1"
    delay = 0
    if k == "ImplicationPropertyExpr":
        need(n["op"] in ("|->", "|=>"), "implication_operator", n["op"])
        a = atom(unwrap(n["left"]))
        delay = int(n["op"] == "|=>")
        n = unwrap(n["right"])
        if not delay and n["kind"] == "ImplicationPropertyExpr":
            # Both antecedents start at the very same sampling event.
            a = f"({a}) && ({atom(unwrap(n['left']))})"
            delay = int(n["op"] == "|=>")
            need(n["op"] in ("|->", "|=>"), "implication_operator", n["op"])
            n = unwrap(n["right"])
    if n.get("op") == "always":
        need(k != "ImplicationPropertyExpr", "nested_always", norm(n))
        n = unwrap(unary(n, "always"))
    if n["kind"] == "AndPropertyExpr":
        return (
            ("nextand" if delay else "and"),
            a,
            atom(unwrap(n["left"])),
            atom(unwrap(unary(n["right"], "s_eventually"))),
        )
    if n.get("op") == "s_eventually":
        rhs = unwrap(unary(n, "s_eventually"))
        if rhs["kind"] == "AndPropertyExpr":
            return (
                ("nextchain" if delay else "chain"),
                a,
                atom(unwrap(rhs["left"])),
                atom(unwrap(unary(rhs["right"], "s_eventually"))),
            )
        q = atom(rhs)
        return ("next" if delay else "resp"), a, q
    negated = n.get("op") == "not"
    if negated:
        n = unwrap(unary(n, "not"))
        need(n["kind"] == "DelayedSequenceExpr", "temporal_pattern", norm(n))
    strong = n["kind"] == "StrongWeakPropertyExpr" and n.get("keyword") == "strong"
    seq = unwrap(n["expr"]) if strong else n
    if seq["kind"] == "ThroughoutSequenceExpr" and not (delay or negated or strong):
        concat = seq["right"]
        first = concat.get("first", {})
        rep = first.get("repetition", {})
        els = concat.get("elements", [])
        need(
            concat["kind"] == "DelayedSequenceExpr"
            and first.get("kind") == "SimpleSequenceExpr"
            and not any(
                x["kind"] == "InvocationExpression" and norm(x["left"]) == "$past"
                for x in nodes(first)
            )
            and rep.get("op") == "->"
            and norm(rep.get("selector")) == "1"
            and len(els) == 1
            and norm(els[0].get("delayVal")) == "1",
            "throughout_pattern",
            norm(seq),
        )
        return (
            "throughnext",
            a,
            atom(unwrap(seq["left"])),
            atom(first["expr"]),
            after_tick(unwrap(els[0]["expr"])),
        )
    if seq["kind"] == "DelayedSequenceExpr":
        els = seq["elements"]
        if (
            len(els) == 2
            and "first" in seq
            and norm(els[0].get("range")) == "1 : $"
            and norm(els[1].get("delayVal")) == "1"
            and not (negated or strong)
        ):
            # Weak PSL closure: after the required first letter there is
            # always a continuation (skip more letters, then B, then C).
            # Validate both atoms; this argument is not valid for strong().
            atom(unwrap(els[0]["expr"]))
            after_tick(unwrap(els[1]["expr"]))
            return "nextsafe" if delay else "safe", a, atom(unwrap(seq["first"]))
        need(len(els) == 1, "sequence_pattern", norm(seq))
        e = els[0]
        if norm(e.get("delayVal", "")) == "1":
            need(not delay and not strong, "sequence_delay", norm(seq))
            first = atom(unwrap(seq["first"])) if "first" in seq else "1'b1"
            q = after_tick(unwrap(e["expr"]))
            if negated:
                return "nextsafe", f"({a}) && ({first})", f"!({q})"
            if "first" not in seq:
                return "nextsafe", a, q
            return "seq1", a, first, q
        need(not negated and "first" not in seq, "sequence_pattern", norm(seq))
        bounds = norm(e.get("range", ""))
        floor = re.fullmatch(r"([0-9]+) : \$", bounds)
        if not floor:
            r = e.get("range", {})
            need(
                r.get("kind") == "SimpleRangeSelect" and norm(r["right"]) == "$",
                "sequence_bounds",
                norm(e),
            )
            start = atom(r["left"])
            need(
                re.fullmatch(rf"(?:{ID}|[0-9]+)(?: \* (?:{ID}|[0-9]+))?", start),
                "sequence_bounds",
                norm(e),
            )
            q = atom(unwrap(e["expr"]))
            return ("paramresp" if strong else "paramweak"), a, q, start, delay
        need(int(floor[1]) <= 255, "sequence_bounds", norm(e))
        q = atom(unwrap(e["expr"]))
        delay += int(floor[1])
        if not strong:
            return "safe", a, "1'b1"  # weak F has no finite bad prefix
        return (f"delayedresp{delay}" if delay > 1 else "next" if delay else "resp"), a, q
    if delay:
        if n["kind"] == "LogicalAndExpression":
            stable = re.fullmatch(rf"\$stable \( ({ID}) \)", norm(n["right"]))
            if stable:
                return "nextstable", a, atom(n["left"]), stable[1]
        return "nextsafe", a, after_tick(n)
    if n.get("op") == "s_nexttime" and norm(n.get("expr")) in ("1 'b 1", "1'b1", "1"):
        return "safe", a, "1'b1"  # sampling clock progress is checked
    return "safe", a, atom(n)


def timing(node):
    s = norm(node)
    m = re.fullmatch(r"@ \( (.*?) \)", s)
    need(m, "event_control", s)
    ev = []
    for t in re.split(r" (?:or|,) ", m[1]):
        t = re.sub(rf" \( ({ID}) \)$", r" \1", t)
        x = re.fullmatch(rf"(posedge|negedge) ({ID})", t)
        need(x, "event_control", s)
        ev.append(x.groups())
    return ev


def constant_reset_writes(branch, events, cfg, mod):
    """Whole-variable NBAs that execute unconditionally on reset assertion.

    Inspect the original process, not muxes after synthesis/X optimization.
    No intervening declarations, timing control, repeated writes or side
    effects. The caller additionally checks the typed RHS at elaboration.
    """
    reset, active = cfg["signal"], cfg["active_level"]
    if ("posedge" if active else "negedge", reset) not in events:
        return []
    if branch["kind"] == "SequentialBlockStatement" and len(branch.get("items", [])) == 1:
        branch = branch["items"][0]
    if (
        branch["kind"] != "ConditionalStatement"
        or norm(branch["predicate"]) != ("" if active else "! ") + reset
    ):
        return []
    params = {
        x["name"]
        for p in nodes(mod)
        if p["kind"] in ("LocalParameterDeclaration", "ParameterDeclaration")
        for x in p["declarators"]
        if isinstance(x, dict)
    }
    then = branch["statement"]
    stmts = then.get("items", []) if then["kind"] == "SequentialBlockStatement" else [then]
    writes = {}
    for st in stmts:
        e = st.get("expr", {})
        if (
            st["kind"] != "ExpressionStatement"
            or e.get("kind") != "NonblockingAssignmentExpression"
            or set(e) != {"kind", "left", "operatorToken", "right"}
            or e["left"]["kind"] != "IdentifierName"
        ):
            return []
        q, rhs = norm(e["left"]), norm(e["right"])
        if q in writes or not (
            e["right"]["kind"]
            in (
                "IntegerLiteralExpression",
                "IntegerVectorExpression",
                "UnbasedUnsizedLiteralExpression",
            )
            or e["right"]["kind"] == "IdentifierName"
            and rhs in params
        ):
            return []
        writes[q] = rhs
    return writes.items()


def frames(m):
    return len(m.initialization.get("steps", [])) or (
        3 if m.initialization["kind"] == "reset" else 1
    )


def timer(m):
    last = frames(m) - 1
    w = max(1, last.bit_length())
    return (
        f"reg settled=1; reg [{w-1}:0] stage=0; wire running=(stage=={last});\n"
        "always @($global_clock) begin settled<=!settled; if(!settled && !running) stage<=stage+1; end\n"
    )


class Adapter:
    def __init__(self, m: Manifest, target: str | None):
        self.m, self.target = m, target
        self.helpers = {}
        self.timebase = timer(m)
        self.i = 0
        self.found = 0
        self.enum_wires = {}
        self.pure = set()
        self.int_temporaries = set()
        self.total_functions = {}
        self.function_constants = {}
        self.function_names = set()
        self.certified_cases = set()
        self.certified_queries = set()
        self.frozen = {}
        self.floating = set()
        self.external_names = set()
        self.has_binds = False
        self.symbols = {}
        self.packed4_types = set()
        self.passive_delays = set()
        self.source_names = Counter()
        self.implicit_connections = False

    def helper(self, kind):
        name = PREFIX + kind
        if name in self.helpers:
            return name
        if kind in ("known", "leaf", "exhaustive"):
            body = f"module {name}(input v); endmodule"
        elif kind == "reset_bit":
            body = f"module {name}(input q,r,g); endmodule"
        elif kind == "symbol_bit":
            body = f"module {name}(output v); (* anyseq *) reg value; assign v=value; endmodule"
        elif kind in ("stored_bit", "frozen_bit"):
            body = f"module {name}(output v); (* anyconst *) reg value; assign v=value; endmodule"
        elif kind.startswith("prefix_window"):
            low, high = map(int, kind.removeprefix("prefix_window").split("_"))
            width = high - low
            body = f"""module {name}(input clk,disabled,a,b,output matched);
{self.timebase} reg old_clk,sa,sb; reg [{high-1}:0] ah=0; reg [{width-1}:0] bh=0;
always @($global_clock) begin if(settled) begin old_clk<=clk; sa<=a; sb<=b; end
if(disabled || !running) begin ah<=0; bh<=0; end
else if(!settled && !old_clk && clk) begin ah<=(ah<<1)|sa; bh<=(bh<<1)|sb; end end
assign matched=ah[{high-1}] && (b || (|bh)); endmodule"""
        elif kind.startswith("prefix"):
            width = int(kind[6:])
            body = f"""module {name}(input clk,disabled,value,output matched);
{self.timebase} reg old_clk,s; reg [{width-1}:0] history=0;
always @($global_clock) begin if(settled) begin old_clk<=clk; s<=value; end
if(disabled || !running) history<=0; else if(!settled && !old_clk && clk) history<=(history<<1)|s; end
assign matched=!disabled && (&history); endmodule"""
        elif kind in ("immediate_assume", "immediate_cover"):
            op = kind.split("_")[1]
            body = f"module {name}(input clk,enable,value); {self.timebase} reg old; always @($global_clock) old<=clk; always @* if(!settled && !old && clk && enable) {op}(value); endmodule"
        elif kind == "invariant":
            body = f"module {name}(input cond); {self.timebase} always @* if(settled && running) assume(cond); endmodule"
        elif kind in ("posedge", "negedge"):
            test = "sig && !old" if kind == "posedge" else "!sig && old"
            body = f"""module {name}(input sig,output tick,gclk);
{self.timebase} reg old; always @($global_clock) old<=sig;
assign tick=!settled && ({test}); (* anyseq *) reg g; assign gclk=g; endmodule"""
        else:
            typ, rule = kind.split("_", 1)
            prop = "assume" if typ == "fair" else "assert"
            ext = (
                ",exception"
                if rule in ("gfnext", "chain", "nextchain", "seq1", "and", "nextand")
                else ""
            )
            if rule == "throughnext":
                ext = ",exception,last_term"
            if rule == "paramresp":
                ext = ",input [7:0] age"
            guarded = rule.startswith("guarded_")
            if guarded:
                rule = rule.removeprefix("guarded_")
                ext += ",enable"
            edge_test = "old_clk && !clk" if rule == "negsafe" else "!old_clk && clk"
            if rule == "negsafe":
                rule = "safe"
            body = f"""module {name}(input clk,disabled,a,c{ext});
{self.timebase} reg old_clk,trigger,sc; wire sa=trigger{' && enable' if guarded else ''}; reg pending=0,accept=0;
wire fire=running && !settled && ({edge_test});
always @($global_clock) if(settled) begin old_clk<=clk; trigger<=a; sc<=c; end
"""
            if rule == "gfpair":
                body += f"always @($global_clock) if(fire) begin accept<=pending && sc; if(pending ? sc : sa) pending<=!pending; end\nalways @* {prop} property(s_eventually(accept));\n"
            elif rule == "gfnext":
                body += f"reg ex; always @($global_clock) if(settled) ex<=exception; always @($global_clock) if(fire) begin accept<=ex || (pending && sc); pending<=sa; end\nalways @* {prop} property(s_eventually(accept));\n"
            elif rule == "throughnext":
                body += "reg finish=0, stop,last; always @($global_clock) if(settled) begin stop<=exception; last<=last_term; end\n"
                body += "wire wait_here=pending || sa; wire bad=fire && !disabled && ((wait_here && !sc) || (finish && !(sc && last))); always @($global_clock) if(disabled) begin pending<=0; finish<=0; end else if(fire) begin pending<=wait_here && !stop; finish<=wait_here && stop; end\n"
                body += (
                    "always @* assume(!bad);\n"
                    if typ == "fair"
                    else "reg failed=0; always @($global_clock) if(bad) failed<=1; always @* assert property(s_eventually(!failed));\n"
                )
            elif rule == "seq1":
                body += "reg last; always @($global_clock) if(settled) last<=exception;\n"
                if typ == "cover":
                    body += "always @($global_clock) if(disabled) pending<=0; else if(fire) pending<=sc;\nalways @* if(fire && !disabled && pending) cover(last);\n"
                else:
                    body += "always @($global_clock) if(disabled) pending<=0; else if(fire) pending<=sa;\nwire bad=fire && !disabled && ((sa && !sc) || (pending && !last));\n"
                    if typ == "fair":
                        body += "always @* assume(!bad);\n"
                    else:
                        body += "reg failed=0; always @($global_clock) if(bad) failed<=1; always @* assert property(s_eventually(!failed));\n"
            elif rule in ("and", "nextand"):
                due = "prior" if rule == "nextand" else "sa"
                body += f"""reg last,prior=0,failed=0;
 always @($global_clock) if(settled) last<=exception;
 always @($global_clock) begin
   if(!running || disabled) begin prior<=0; pending<=0; accept<=1; end
   else if(fire) begin prior<=sa; pending<=(pending || {due}) && !last;
     accept<=last || !(pending || {due}); if({due} && !sc) failed<=1;
   end end
 always @* {prop} property(s_eventually(accept && !failed));\n"""
            elif rule in ("chain", "nextchain"):
                # F(B && F C): transfer obligations at B, discharge at C
                # (including simultaneous B,C). Alternate the two justice sets.
                active = "pending" if rule == "nextchain" else "(pending || sa)"
                new_b = (
                    "sa || (pending && !sc)" if rule == "nextchain" else "(pending || sa) && !sc"
                )
                body += f"""reg last,wait_c=0,turn=0;
 always @($global_clock) if(settled) last<=exception;
 always @($global_clock) begin
   if(!running || disabled) begin pending<=0; wait_c<=0; turn<=0; accept<=1; end
   else if(fire) begin pending<={new_b}; wait_c<=(wait_c || ({active} && sc)) && !last;
     accept<=turn && (!wait_c || last);
     if(turn ? (!wait_c || last) : (!pending || sc)) turn<=!turn;
   end end
 always @* {prop} property(s_eventually(accept));\n"""
            elif typ == "cover":
                body += "always @* if(fire && !disabled) cover(sc);\n"
            elif rule == "paramresp":
                body += "wire [255:0] young; genvar i; generate for(i=0;i<256;i=i+1) begin:stage_bit reg q=0; wire incoming; if(i==0) assign incoming=sa; else assign incoming=young[i-1]; always @($global_clock) if(disabled || !running) q<=0; else if(fire) q<=incoming; assign young[i]=q; end endgenerate wire due=pending || (age==0 ? sa : young[age-1]); always @($global_clock) if(disabled || !running) begin pending<=0; accept<=1; end else if(fire) begin pending<=due && !sc; accept<=!due || sc; end\n"
                body += f"always @* {prop} property(s_eventually(accept));\n"
            elif rule.startswith("delayedresp"):
                width = int(rule.removeprefix("delayedresp"))
                body += f"reg [{width-1}:0] young=0; wire due=pending || young[{width-1}]; always @($global_clock) if(disabled || !running) begin young<=0; pending<=0; accept<=1; end else if(fire) begin young<=(young<<1)|sa; pending<=due && !sc; accept<=!due || sc; end always @* {prop} property(s_eventually(accept));\n"
            elif rule.startswith("repeat"):
                width = int(rule.removeprefix("repeat").removeprefix("next"))
                deferred = rule.startswith("repeatnext")
                body += f"reg [{width-1}:0] attempts=0; always @($global_clock) if(disabled) attempts<=0; else if(fire) attempts<=(attempts<<1)|sa;\n"
                due = (
                    "(|attempts)"
                    if deferred
                    else "sa"
                    if width == 1
                    else f"(sa || (|attempts[{width-2}:0]))"
                )
                bad = f"fire && !disabled && {due} && !sc"
                body += (
                    f"always @* assume(!({bad}));\n"
                    if typ == "fair"
                    else f"reg failed=0; always @($global_clock) if({bad}) failed<=1; always @* assert property(s_eventually(!failed));\n"
                )
            elif rule == "nextsafe":
                body += (
                    "always @($global_clock) if(disabled) pending<=0; else if(fire) pending<=sa;\n"
                )
                if typ == "fair":
                    body += "always @* if(fire && !disabled && pending) assume(sc);\n"
                else:
                    body += "reg failed=0; always @($global_clock) if(fire && !disabled && pending && !sc) failed<=1; always @* assert property(s_eventually(!failed));\n"
            elif rule == "safe" and typ == "fair":
                body += "always @* if(fire && !disabled && sa) assume(sc);\n"
            elif rule == "safe":
                body += "always @($global_clock) if(fire && !disabled && sa && !sc) pending<=1;\nalways @* assert property(s_eventually(!pending));\n"
            else:
                upd = "(pending && !sc) || sa" if rule == "next" else "(pending || sa) && !sc"
                body += f"""always @($global_clock) begin
 if(!running || disabled) begin pending<=0; accept<=1; end
 else if(fire) begin pending<={upd}; accept<=sc || !(pending || sa); end
 end
 always @* {prop} property(s_eventually(accept));\n"""
            if typ == "live":
                body += "always @* if(fire && !disabled) cover(sa);\n"
            body += "endmodule"
        self.helpers[name] = body
        return name

    def suffix_only_bit(self, mod, name):
        """May the IEEE zero default replace a symbolic initial bit here?

        Only an unconditional input-copy on the sampling clock, read solely
        by tail properties (FG/GF). Its initial value affects at most the
        first sample, never the truth of a tail property or other RTL state.
        """
        if (
            mod["header"]["name"] != self.m.top
            or len(self.m.clocks) != 1
            or self.has_binds
            or self.implicit_connections
            or name in self.external_names
        ):
            return False
        clk = self.m.clocks[0]["signal"]
        inputs = {
            p["declarator"]["name"]
            for p in nodes(mod["header"])
            if p["kind"] == "ImplicitAnsiPort" and p["header"].get("direction") == "input"
        }
        writes, reads = 0, 0
        for st in mod.get("members", []):
            if st["kind"] in ("AlwaysBlock", "AlwaysFFBlock"):
                tc = st["statement"]
                expr = tc.get("statement", {}).get("expr", {})
                if (
                    expr.get("kind") == "NonblockingAssignmentExpression"
                    and norm(expr["left"]) == name
                    and expr["right"]["kind"] == "IdentifierName"
                    and norm(expr["right"]) in inputs
                    and ("posedge", clk) in timing(tc["timingControl"])
                ):
                    writes += 1
            if st["kind"] == "ConcurrentAssertionMember":
                spec = st["statement"]["propertySpec"]
                if (
                    norm(spec.get("clocking")) == f"@ ( posedge {clk} )"
                    and set(spec) == {"kind", "expr", "clocking"}
                    and spec["expr"].get("kind") == "ImpliesPropertyExpr"
                ):
                    try:
                        rule = temporal(spec["expr"])[0]
                    except Unsupported:
                        continue
                    if rule in ("gf", "gfpair", "gfnext"):
                        reads += re.findall(ID, norm(spec["expr"])).count(name)
        return writes == 1 and reads > 0 and self.source_names[name] == 2 + reads

    def module(self, mod):
        members = mod.get("members", [])
        decls = {}
        default_clk = None
        default_d = None
        bit_decls = {
            id(v)
            for n in [*members, *nodes(mod["header"])]
            if n["kind"] in ("DataDeclaration", "VariablePortHeader", "NetPortHeader")
            for v in (n.get("type", n.get("dataType", {})),)
            if v.get("kind") == "BitType"
        }
        bit_params = {
            id(n["type"])
            for n in nodes(mod)
            if n["kind"] in ("ParameterDeclaration", "LocalParameterDeclaration") and "type" in n
        }

        for (owner, name), fn in self.total_functions.items():
            if owner == mod["header"]["name"]:
                bit_params.update(id(x) for x in nodes(fn["prototype"]) if x["kind"] == "BitType")

        # A bit-valued return with an unconditional total return on all paths
        # is a value conversion, not an implicitly zero-initialized variable.
        def returns(st):
            if st["kind"] == "ReturnStatement":
                return "returnValue" in st
            if st["kind"] == "SequentialBlockStatement":
                return any(returns(s) for s in st.get("items", []))
            return (
                st["kind"] == "ConditionalStatement"
                and returns(st["statement"])
                and returns(st.get("elseClause", {}).get("clause", {"kind": ""}))
            )

        for fn in nodes(mod):
            if fn["kind"] != "FunctionDeclaration":
                continue
            proto = fn["prototype"]
            body = list(nodes(fn.get("items", [])))
            literals = {
                "IntegerVectorExpression",
                "IntegerLiteralExpression",
                "UnbasedUnsizedLiteralExpression",
            }
            if any(returns(s) for s in fn.get("items", [])) and all(
                x["kind"] not in ("DisableStatement", "EmptyReturnStatement")
                and (
                    x["kind"] != "ReturnStatement"
                    or x.get("returnValue", {}).get("kind") in literals
                    and not XZ.search(norm(x["returnValue"]))
                )
                and x.get("identifier") != norm(proto["name"])
                for x in body
            ):
                bit_params.update(
                    id(x)
                    for x in proto.values()
                    if isinstance(x, dict) and x.get("kind") == "BitType"
                )
            if proto.get("lifetime") == "automatic":
                for d in body:
                    if (
                        d["kind"] == "DataDeclaration"
                        and d["type"]["kind"] == "BitType"
                        and (
                            "const" in d.get("modifiers", [])
                            or all(
                                # Fresh automatic frame; literal initializer and
                                # read-only uses in return expressions only.
                                item["kind"] in ("DataDeclaration", "ReturnStatement")
                                for item in fn.get("items", [])
                            )
                            and not any(
                                x["kind"].endswith("AssignmentExpression")
                                or "increment" in x["kind"].lower()
                                or "decrement" in x["kind"].lower()
                                or x["kind"] == "InvocationExpression"
                                for x in body
                            )
                        )
                        and "static" not in d.get("modifiers", [])
                        and all(
                            x.get("initializer", {}).get("expr", {}).get("kind") in literals
                            and not XZ.search(norm(x["initializer"]))
                            for x in d["declarators"]
                            if isinstance(x, dict)
                        )
                    ):
                        bit_params.add(id(d["type"]))
        for td in members:
            if td["kind"] == "TypedefDeclaration" and td["type"]["kind"] == "BitType":
                # An alias consumed solely as an elaboration parameter type
                # cannot allocate implicit runtime storage. Count globally to
                # reject alias chains, imported aliases, and shadowing.
                name = td["name"]
                uses = sum(
                    p["kind"] in ("ParameterDeclaration", "LocalParameterDeclaration")
                    and norm(p.get("type")) == name
                    for p in nodes(mod)
                )
                if self.source_names[name] == 1 + uses:
                    bit_params.add(id(td["type"]))
        for seq in nodes(mod):
            if seq["kind"] == "SequenceDeclaration":
                # Local frames of erased sequences never exist in the model.
                # expand() rejects declarations with locals when referenced.
                bit_params.update(
                    id(v["type"])
                    for v in nodes(seq)
                    if v["kind"] == "LocalVariableDeclaration" and "type" in v
                )
        zero_defaults = set()
        bit_candidates = {
            id(d["type"])
            for proc in members
            if proc["kind"] == "AlwaysCombBlock"
            and proc["statement"]["kind"] == "SequentialBlockStatement"
            for d in proc["statement"].get("items", [])
            if d["kind"] == "DataDeclaration" and norm(d["type"]) == "bit"
        }
        if symbolic(self.m):
            allowed = bit_params | bit_decls | bit_candidates
            for n in nodes(mod):
                if n["kind"] == "BitType":
                    need(id(n) in allowed, "two_state_local", f"{mod['header']['name']}: {norm(n)}")
                if n["kind"] in ("TypedefDeclaration", "TypeParameterDeclaration"):
                    need(
                        not any(
                            x["kind"] in ("ByteType", "ShortIntType", "IntType", "LongIntType")
                            for x in nodes(n)
                        ),
                        "two_state_typedef",
                        norm(n)[:120],
                    )
            continuous = {
                norm(a["left"])
                for st in members
                if st["kind"] == "ContinuousAssign"
                for a in st["assignments"]
                if isinstance(a, dict)
                and a.get("kind") == "AssignmentExpression"
                and a["left"]["kind"] == "IdentifierName"
            }
            for decl in members:
                if decl["kind"] == "DataDeclaration" and id(decl["type"]) in bit_decls:
                    for v in decl["declarators"]:
                        if isinstance(v, dict):
                            if (
                                set(v) == {"kind", "name"}
                                and norm(decl["type"]) == "bit"
                                and self.suffix_only_bit(mod, v["name"])
                            ):
                                zero_defaults.add(id(v))
                                continue
                            need(
                                v["name"] in continuous
                                or (
                                    v.get("initializer", {}).get("expr", {}).get("kind")
                                    in (
                                        "IntegerLiteralExpression",
                                        "IntegerVectorExpression",
                                        "UnbasedUnsizedLiteralExpression",
                                    )
                                    and not XZ.search(norm(v["initializer"]))
                                ),
                                "two_state_storage",
                                norm(decl),
                            )
            for hdr in nodes(mod["header"]):
                if (
                    hdr["kind"] in ("VariablePortHeader", "NetPortHeader")
                    and id(hdr.get("dataType")) in bit_decls
                ):
                    need(hdr.get("direction") == "input", "two_state_storage", norm(hdr))
        for s in members:
            k = s["kind"]
            if k == "PropertyDeclaration":
                decls[s["name"]] = s
            if k == "ClockingDeclaration":
                need(
                    s.get("globalOrDefault") == "default" and not s.get("items"),
                    "clocking_block",
                    norm(s),
                )
                default_clk = "@ " + text(s["event"])
            if k == "DefaultDisableDeclaration":
                default_d = s["expr"]

        # Only direct, unshadowed packed declarations have a lexical sample default.
        declarations = {}
        direct_declarations = {}
        all_decl = Counter(
            x["name"]
            for x in nodes(mod)
            if isinstance(x.get("name"), str) and x["kind"] != "NamedPortConnection"
        )
        # A local import or generate-loop variable can shadow a module signal
        # without introducing a normal Declarator in Slang's CST.
        for x in nodes(mod):
            if x["kind"] == "LoopGenerate":
                all_decl[x.get("identifier", "")] += 1

        def record(decl, dtype):
            name = decl["name"]
            if not decl.get("dimensions") and (
                dtype.get("kind") in ("RegType", "LogicType", "BitType", "ImplicitType")
                or dtype.get("kind") == "NamedType"
                and norm(dtype) in self.packed4_types
            ):
                value = (dtype, decl.get("initializer", {}).get("expr"))
                if all_decl[name] == 1:
                    declarations[name] = value
                return value

        inherited = {}
        for p in nodes(mod["header"]):
            if p["kind"] == "ImplicitAnsiPort":
                hdr = p.get("header", {})
                dt = hdr.get("dataType", {})
                if hdr.get("direction") or dt != {"kind": "ImplicitType"} or "netType" in hdr:
                    inherited = dt
                if "initializer" not in p["declarator"]:
                    value = record(p["declarator"], inherited)
                    if value:
                        direct_declarations[p["declarator"]["name"]] = value

        def record_members(items):
            for n in items:
                if n["kind"] in ("NetDeclaration", "DataDeclaration"):
                    for decl in n["declarators"]:
                        if isinstance(decl, dict) and (
                            n["kind"] != "NetDeclaration" or "initializer" not in decl
                        ):
                            value = record(decl, n.get("type", {}))
                            if value and items is members:
                                direct_declarations[decl["name"]] = value

        record_members(members)
        lexical = direct_declarations.copy()
        shadows = set()
        sequences = {}
        scope = [id(mod)]

        def enter(items):
            for decl in items:
                if "name" in decl and isinstance(decl["name"], str):
                    shadows.add(decl["name"])
                if decl["kind"] == "FunctionDeclaration":
                    shadows.add(norm(decl["prototype"]["name"]))
                for name in (
                    x["name"]
                    for x in nodes(decl)
                    if x["kind"] == "Declarator" and isinstance(x.get("name"), str)
                ):
                    # Only direct module items introduce a signal here.
                    if decl["kind"] in (
                        "DataDeclaration",
                        "NetDeclaration",
                        "ParameterDeclarationStatement",
                        "GenvarDeclaration",
                    ):
                        shadows.add(name)
                        lexical.pop(name, None)
                if decl["kind"] == "SequenceDeclaration":
                    sequences[decl["name"]] = (decl, scope[-1])
                if decl["kind"] in ("NetDeclaration", "DataDeclaration"):
                    for v in decl["declarators"]:
                        if isinstance(v, dict) and not v.get("dimensions"):
                            lexical[v["name"]] = (
                                decl["type"],
                                v.get("initializer", {}).get("expr")
                                if decl["kind"] == "DataDeclaration"
                                else None,
                            )

        enter(members)
        shadows.clear()
        sequences = {name: (decl, scope[-1]) for name, (decl, _) in sequences.items()}
        for port in nodes(mod["header"]):
            if (
                port["kind"] == "ImplicitAnsiPort"
                and not port["declarator"].get("dimensions")
                and port.get("header", {}).get("dataType", {}).get("kind") == "NamedType"
            ):
                lexical[port["declarator"]["name"]] = (port["header"]["dataType"], None)

        def fresh(tag):
            self.i += 1
            return f"{PREFIX}{tag}{self.i}"

        def probe_word(arg: str, prefix: list[str], kind: str = "known") -> None:
            b = fresh("operand")
            prefix.append(
                f"wire [$bits({arg})-1:0] {b}=({arg}); "
                f"for (genvar {b}i=0; {b}i<$bits({arg}); {b}i++) begin "
                f"{self.helper(kind)} {b}k({b}[{b}i]); end"
            )

        certificates = {}
        inputs = {
            p["declarator"]["name"]
            for p in nodes(mod["header"])
            if p["kind"] == "ImplicitAnsiPort"
            and p.get("header", {}).get("direction") == "input"
            and "var" not in norm(p["header"]).split()
        }
        rtl_calls = {}
        for process in members:
            if process["kind"] not in (
                "AlwaysBlock",
                "AlwaysFFBlock",
                "AlwaysCombBlock",
                "ContinuousAssign",
            ):
                continue
            certified = certificates[id(process)] = []
            for call in nodes(process):
                if (
                    process["kind"] == "ContinuousAssign"
                    and call["kind"] == "InvocationExpression"
                    and (mod["header"]["name"], norm(call["left"])) in self.total_functions
                ):
                    argv = [
                        atom(unwrap(p["expr"]))
                        for p in call["arguments"]["parameters"]
                        if isinstance(p, dict) and p["kind"] == "OrderedArgument"
                    ]
                    need(
                        not set(re.findall(ID, " ".join(argv))) & self.function_names,
                        "implicit_sample_call",
                        norm(call),
                    )
                    for v in argv:
                        probe_word(v, certified)
                    probe_word(
                        PREFIX + "return_" + norm(call["left"]) + "(" + ", ".join(argv) + ")",
                        certified,
                    )
                if call["kind"] != "InvocationExpression" or norm(call["left"]) not in BIT_QUERY:
                    continue
                params = call.get("arguments", {}).get("parameters", [])
                if len(params) != 1 or params[0].get("kind") != "OrderedArgument":
                    continue
                arg = norm(unwrap(params[0]["expr"]))
                if arg not in inputs & declarations.keys() or any(
                    x["kind"] in ("ForLoopStatement", "DataDeclaration", "PackageImportDeclaration")
                    for x in nodes(process)
                ):
                    continue
                probe_word(arg, certified, "leaf")
                self.certified_queries.add(id(call["left"]))
                rtl_calls[id(call)] = "1'b0" if norm(call["left"]) == "$isunknown" else text(call)
            for case in nodes(process):
                if case["kind"] != "CaseStatement" or (
                    case.get("caseKeyword"),
                    case.get("matchesOrInside"),
                ) not in (("casez", None), ("case", "inside")):
                    continue
                selector = norm(case["expr"])
                parts = (
                    case["expr"]["expressions"]
                    if case["expr"]["kind"] == "ConcatenationExpression"
                    else [case["expr"]]
                )
                selectors = [norm(p) for p in parts if isinstance(p, dict)]
                bases = {s.split(" . ")[0] for s in selectors}
                direct = {
                    x.get("name")
                    for x in nodes(
                        [
                            mod["header"],
                            *[
                                v
                                for v in members
                                if v["kind"] in ("NetDeclaration", "DataDeclaration")
                            ],
                        ]
                    )
                    if x["kind"] == "Declarator"
                }
                if (
                    not all(re.fullmatch(rf"{ID}(?: \. {ID})?", s) for s in selectors)
                    or not bases <= direct
                    or any(all_decl[b] != 1 for b in bases)
                    or any(
                        x["kind"].endswith("AssignmentExpression")
                        and x["kind"] != "NonblockingAssignmentExpression"
                        and bases.intersection(re.findall(ID, norm(x.get("left", ""))))
                        for x in nodes(process)
                    )
                    or any(
                        x["kind"]
                        in (
                            "ForLoopStatement",
                            "DataDeclaration",
                            "PackageImportDeclaration",
                            "ParameterDeclaration",
                            "LocalParameterDeclaration",
                            "TypedefDeclaration",
                        )
                        for x in nodes(process)
                    )
                    or any(
                        x.get("name") == selector
                        or x.get("identifier") == selector
                        and x["kind"] in ("GenvarDeclaration", "ForVariableDeclaration")
                        for x in nodes(process)
                    )
                ):
                    continue
                labels = [
                    v
                    for i in case["items"]
                    for v in i.get("expressions", [])
                    if isinstance(v, dict)
                ]
                if (
                    not labels
                    or set(re.findall(ID, norm(process))) & self.function_names
                    or any(
                        "increment" in x["kind"].lower()
                        or "decrement" in x["kind"].lower()
                        or x["kind"] in ("ForVariableDeclaration", "AliasStatement")
                        for x in nodes(process)
                    )
                    or any(
                        n["kind"]
                        not in (
                            "ValueRangeExpression",
                            "IntegerLiteralExpression",
                            "IntegerVectorExpression",
                            "IdentifierName",
                            "AddExpression",
                        )
                        for n in nodes(labels)
                    )
                    or XZ.search(norm(labels))
                ):
                    continue
                # The actual connected port must be known, not merely declared logic.
                for label in labels:
                    terms = (
                        [label]
                        if label["kind"] != "ValueRangeExpression"
                        else [label["left"], label["right"]]
                    )
                    for term in terms:
                        if any(x["kind"] == "IdentifierName" for x in nodes(term)):
                            val = fresh("label")
                            certified.append(
                                f"localparam {val}=({norm(term)}); "
                                f"if ($isunknown({val})) __vigil_unknown_case_label {val}x();"
                            )
                probe_word(selector, certified, "leaf")
                self.certified_cases.add(id(case))
                if case["caseKeyword"] == "casez":
                    case["caseKeyword"] = "case"

        def unwrap_name(n):
            while (
                n["kind"]
                in (
                    "SimplePropertyExpr",
                    "SimpleSequenceExpr",
                    "ParenthesizedPropertyExpr",
                    "ParenthesizedSequenceExpr",
                )
                and "repetition" not in n
            ):
                need(
                    set(n) <= {"kind", "openParen", "closeParen", "expr"},
                    "sequence_modifier",
                    norm(n),
                )
                n = n["expr"]
            return n

        module_imports = {
            id(x)
            for x in [*members, *nodes(mod["header"])]
            if x["kind"] == "PackageImportDeclaration"
        }

        def assertion(n, proc_clk=None, guard=None):
            k = n["kind"]
            label = n.get("label", {}).get("name")
            assert_k = k in ("AssertPropertyStatement", "ImmediateAssertStatement")
            sel = assert_k and (label == self.target or self.target is None)
            action = n.get("action", {})
            need(passive_action(action, self.function_names), "assertion_action", norm(n)[:250])
            if assert_k and not sel:
                return ""
            need(
                action.get("statement", {"kind": "EmptyStatement"})["kind"] == "EmptyStatement",
                "assertion_action",
                norm(n)[:250],
            )
            immediate = k in ("ImmediateAssumeStatement", "ImmediateCoverStatement")
            if immediate:
                need(
                    proc_clk is not None
                    and set(n)
                    <= {"kind", "keyword", "openParen", "expr", "closeParen", "action", "label"}
                    and action
                    == {
                        "kind": "ActionBlock",
                        "statement": {"kind": "EmptyStatement", "semicolon": ";"},
                    },
                    "immediate_action",
                    norm(n),
                )
            need(
                immediate
                or k
                in (
                    "AssertPropertyStatement",
                    "AssumePropertyStatement",
                    "RestrictPropertyStatement",
                    "CoverPropertyStatement",
                ),
                "procedural_assertion",
                norm(n)[:220],
            )
            spec = {"kind": "PropertySpec", "expr": n["expr"]} if immediate else n["propertySpec"]
            inner = unwrap_name(spec["expr"])
            sname = norm(inner)
            args_by_name = {}
            if inner["kind"] == "InvocationExpression" and norm(inner["left"]) in decls:
                sname = norm(inner["left"])
                need(
                    not any(
                        x["kind"] == "PackageImportDeclaration"
                        for x in nodes(mod)
                        if id(x) not in module_imports
                    )
                    and not shadows.intersection(
                        re.findall(ID, norm(decls[sname]["propertySpec"]))
                    ),
                    "property_call_scope",
                    sname,
                )
                ports = [
                    p
                    for p in decls[sname].get("portList", {}).get("ports", [])
                    if isinstance(p, dict)
                ]
                args = [v for v in inner["arguments"]["parameters"] if isinstance(v, dict)]
                need(
                    len(ports) == len(args)
                    and ports
                    and all(
                        set(p) == {"kind", "name", "type"}
                        and p["type"] == {"kind": "ImplicitType"}
                        and v["kind"] == "OrderedArgument"
                        and unwrap(v["expr"])["kind"]
                        in ("IdentifierName", "IdentifierSelectName", "ScopedName")
                        for p, v in zip(ports, args)
                    ),
                    "property_arguments",
                    norm(inner),
                )
                args_by_name = {p["name"]: unwrap(v["expr"]) for p, v in zip(ports, args)}
            if sname in decls:
                free = re.findall(
                    ID,
                    norm(decls[sname]["propertySpec"])
                    + " "
                    + (default_clk or "")
                    + " "
                    + norm(default_d or ""),
                )
                need(not shadows.intersection(free), "property_call_scope", sname)
                dec = decls[sname]
                inner_spec = dec["propertySpec"]
                if args_by_name:
                    from copy import deepcopy

                    inner_spec = deepcopy(inner_spec)
                    for x in list(nodes(inner_spec)):
                        if x["kind"] == "ScopedName":
                            need(
                                not set(re.findall(ID, norm(x))) & args_by_name.keys(),
                                "property_arguments",
                                norm(x),
                            )
                        if x.get("identifier") in args_by_name:
                            need(x["kind"] == "IdentifierName", "property_arguments", norm(x))
                            actual = deepcopy(args_by_name[x["identifier"]])
                            x.clear()
                            x.update(actual)
                need(
                    not (spec.keys() & inner_spec.keys() - {"kind", "expr"})
                    and set(dec)
                    <= {"kind", "keyword", "name", "semi", "propertySpec", "optionalSemi", "end"}
                    | ({"portList"} if args_by_name else set()),
                    "property_wrapper",
                    sname,
                )
                spec = {**spec, **inner_spec}
            clk = timing(spec.get("clocking", proc_clk or default_clk or ""))
            need(len(clk) == 1, "sampling_event", clk)
            if proc_clk is not None:
                need(timing(proc_clk) == clk, "procedural_sampling_event", norm(proc_clk))
            dis = spec["disable"]["expr"] if "disable" in spec else default_d
            probes = []

            def expression(tree, has_prior=False):
                def rewrite(n, boolean=False):
                    if not isinstance(n, dict):
                        return [rewrite(v) for v in n] if isinstance(n, list) else n
                    if n["kind"] != "InvocationExpression":
                        need(
                            n.get("identifier") not in self.function_names,
                            "implicit_sample_call",
                            norm(n),
                        )
                        return {
                            k: rewrite(
                                v,
                                (
                                    n["kind"] in ("LogicalAndExpression", "LogicalOrExpression")
                                    and k in ("left", "right")
                                )
                                or (n["kind"] == "UnaryLogicalNotExpression" and k == "operand")
                                or (
                                    boolean
                                    and n["kind"] == "ParenthesizedExpression"
                                    and k == "expression"
                                ),
                            )
                            for k, v in n.items()
                        }
                    fn = norm(n["left"])
                    argv = n.get("arguments", {}).get("parameters", [])
                    if (mod["header"]["name"], fn) in self.total_functions:
                        need(
                            all(v == "," or v.get("kind") == "OrderedArgument" for v in argv),
                            "sampled_function",
                            norm(n),
                        )
                        args = [atom(unwrap(v["expr"])) for v in argv if isinstance(v, dict)]
                        need(
                            not set(re.findall(ID, " ".join(args))) & self.function_names,
                            "implicit_sample_call",
                            norm(n),
                        )
                        for v in args:
                            probe_word(v, probes)
                        call = fn + "(" + ", ".join(args) + ")"
                        probe_word(PREFIX + "return_" + call, probes)
                        token = fresh("expr")
                        subs[token] = call
                        return {"kind": "IdentifierName", "identifier": token}
                    need(
                        (
                            len(argv) == 1
                            or fn == "$past"
                            and len(argv) == 3
                            and argv[1] == ","
                            and argv[2].get("kind") == "OrderedArgument"
                        )
                        and argv[0].get("kind") == "OrderedArgument",
                        "sampled_function",
                        norm(n),
                    )
                    arg = unwrap(argv[0]["expr"])
                    nested = [x for x in nodes(arg) if x["kind"] == "InvocationExpression"]
                    if nested:
                        need(
                            all(
                                norm(x["left"]) in self.pure | QUERY | BIT_QUERY
                                or (mod["header"]["name"], norm(x["left"])) in self.pure
                                for x in nested
                            ),
                            "nested_sample_call",
                            norm(arg),
                        )
                        v = expression(arg)
                    else:
                        v = atom(arg)
                        need(
                            not set(re.findall(ID, v)) & self.function_names,
                            "implicit_sample_call",
                            v,
                        )
                    if (
                        fn in QUERY | BIT_QUERY
                        or fn in self.pure
                        or (mod["header"]["name"], fn) in self.pure
                    ):
                        if fn in BIT_QUERY:
                            probe_word(v, probes)
                        replacement = "1'b0" if fn == "$isunknown" else f"{fn}({v})"
                    else:
                        need(
                            fn in ("$past", "$stable", "$changed", "$rose", "$fell"),
                            "sampled_function",
                            norm(n),
                        )
                        b = fresh("hist")
                        depth = "1" if len(argv) == 1 else atom(unwrap(argv[2]["expr"]))
                        need(re.fullmatch(rf"{ID}|[0-9]+", depth), "history_depth", depth)
                        probes.append(
                            f"localparam {b}N={depth}; if ($isunknown({b}N) || {b}N<1 || {b}N>8) __vigil_bad_depth {b}err();"
                        )
                        # Re-elaborate the operand at its declaration defaults. Unknown
                        # identifiers must be elaboration constants, never guessed signals.
                        defaults = {}

                        def default_expr(x, field=False):
                            if isinstance(x, list):
                                return [default_expr(y) for y in x]
                            if not isinstance(x, dict):
                                return x
                            y = dict(x)
                            if x["kind"] == "ScopedName":
                                need(x["separator"] in (".", "::"), "sample_default", norm(x))
                                if x["separator"] == "::":
                                    return y
                                y["left"] = default_expr(x["left"])
                                y["right"] = default_expr(x["right"], True)
                                return y
                            if (
                                x["kind"] in ("IdentifierSelectName", "IdentifierName")
                                and not field
                            ):
                                sig = x["identifier"]
                                if sig in lexical:
                                    if sig not in defaults:
                                        dt, init = lexical[sig]
                                        need(
                                            dt.get("kind")
                                            in (
                                                "LogicType",
                                                "RegType",
                                                "BitType",
                                                "ImplicitType",
                                                "NamedType",
                                            ),
                                            "sample_default",
                                            sig,
                                        )
                                        if init:
                                            need(
                                                init["kind"]
                                                in (
                                                    "IntegerLiteralExpression",
                                                    "IntegerVectorExpression",
                                                    "UnbasedUnsizedLiteralExpression",
                                                )
                                                and not XZ.search(norm(init)),
                                                "sample_default",
                                                norm(init),
                                            )
                                        dname = fresh("default")
                                        value = (
                                            norm(init)
                                            if init
                                            else "'0"
                                            if dt.get("kind") == "BitType"
                                            else "__vigil_default_X"
                                        )
                                        probes.append(
                                            f"localparam type({sig}) {dname}=type({sig})'({value});"
                                        )
                                        defaults[sig] = dname
                                    y["identifier"] = defaults[sig]
                            for key, value in x.items():
                                if isinstance(value, (list, dict)):
                                    y[key] = default_expr(value)
                            return y

                        # The default calculation may not call user code with hidden reads.
                        if has_prior and depth == "1":
                            default = "'0"
                        elif (
                            arg["kind"] == "IdentifierSelectName"
                            and arg["identifier"] in lexical
                            and lexical[arg["identifier"]][0]["kind"] in ("LogicType", "RegType")
                            and lexical[arg["identifier"]][1] is None
                        ):
                            # Selecting any part of an all-X packed word is all-X,
                            # including an unknown or out-of-range default index.
                            default = "__vigil_default_X"
                        else:
                            need(not nested, "sample_default_call", norm(arg))
                            default = norm(default_expr(arg))
                        probe_word(v, probes)
                        g, t, p = b + "g", b + "t", b + "p"
                        probes.append(
                            f"localparam [$bits({v})-1:0] {b}def=({default}); "
                            f"localparam bit [$bits({v})-1:0] {b}bits={b}def; "
                            f"wire {g},{t}; {self.helper(clk[0][0])} {b}i({clk[0][1]},{t},{g}); "
                            f"reg [$bits({v})-1:0] {b}s=0; always @(posedge {g}) {b}s<={v}; "
                            f"for(genvar k{b}=0;k{b}<{b}N;k{b}++) begin : {b}pipe "
                            f"reg [$bits({v})-1:0] q={b}bits; reg valid=0; "
                            f"if(k{b}==0) begin always @(posedge {g}) if({t}) begin q<={b}s; valid<=1; end end "
                            f"else always @(posedge {g}) if({t}) begin q<={b}pipe[k{b}-1].q; valid<={b}pipe[k{b}-1].valid; end end "
                            f"wire {b}valid={b}pipe[{b}N-1].valid; wire type({v}) {p}=type({v})'({b}pipe[{b}N-1].q);"
                        )
                        valid = f"({b}valid || !$isunknown({b}def))"
                        if fn == "$past":
                            subset = re.fullmatch(
                                rf"\( ({ID}) & \$past \( \1 \) \) == \$past \( \1 \)", norm(tree)
                            )

                            def operand(x):
                                while x["kind"] == "ParenthesizedExpression":
                                    x = x["expression"]
                                return x

                            boundary = operand(tree)
                            direct_equality = boundary["kind"] == "EqualityExpression" and any(
                                operand(boundary[k]) is n for k in ("left", "right")
                            )
                            if (
                                direct_equality
                                or subset
                                and subset[1] == v
                                or re.fullmatch(
                                    rf"\( \$past \( {re.escape(v)} \) == [0-9]+ \)", norm(tree)
                                )
                            ):
                                if immediate:
                                    sampled_valid = fresh("cached_valid")
                                    probes.append(
                                        f"reg {sampled_valid}; always @(posedge {g}) {sampled_valid}<=({valid});"
                                    )
                                    first_guards.append(sampled_valid)
                                else:
                                    first_guards.append(valid)
                            elif n is not tree and not (has_prior and depth == "1"):
                                probes.append(
                                    f"if ($isunknown({'|' if boolean else ''}{b}def)) __vigil_four_state_past {b}err();"
                                )
                            replacement = p
                        elif fn in ("$stable", "$changed"):
                            replacement = f"({valid} && (({v}) == {p}))"
                            if fn == "$changed":
                                replacement = f"!{replacement}"
                        else:
                            level = int(fn == "$rose")
                            replacement = f"(((({v}) & 1'b1)==1'b{level}) && ((!{b}valid && $isunknown({b}def[0])) || (({p} & 1'b1)!=1'b{level})))"
                        if immediate:
                            # Execution-frame ordinary terms stay live, but sampled
                            # functions return the cached source-boundary observation.
                            obs = fresh("cached")
                            probes.append(
                                f"var type({replacement}) {obs}; always @(posedge {g}) {obs}<=({replacement});"
                            )
                            replacement = obs
                    token = fresh("expr")
                    subs[token] = replacement
                    return {"kind": "IdentifierName", "identifier": token}

                first_guards = []
                subs = {}
                rendered = atom(rewrite(tree))
                for token, value in subs.items():
                    rendered = re.sub(rf"\b{token}\b", lambda _: value, rendered)
                return " && ".join([*first_guards, f"({rendered})"]) if first_guards else rendered

            if immediate:
                need(clk[0][0] == "posedge", "immediate_clock", clk)
                cond = expression(n["expr"])
                h = self.helper(
                    "immediate_assume" if k == "ImmediateAssumeStatement" else "immediate_cover"
                )
                return (
                    " ".join(probes)
                    + f" {h} {fresh('imm')}({clk[0][1]}, {guard or '1'}, |({cond}));"
                )
            dis_calls = [norm(x["left"]) for x in nodes(dis) if x["kind"] == "InvocationExpression"]
            if dis_calls:
                need(
                    all(
                        fn in self.pure | QUERY | BIT_QUERY
                        or (mod["header"]["name"], fn) in self.pure
                        for fn in dis_calls
                    ),
                    "disable_function",
                    norm(dis),
                )
                ds = expression(dis)
            else:
                ds = atom(dis) if dis else "1'b0"
                need(not set(re.findall(ID, ds)) & self.function_names, "implicit_sample_call", ds)
            reset_macro = re.fullmatch(rf"({ID}) === 1 'b 1 \|\| \1 === 1 'b [xX]", ds)
            if reset_macro:
                v = reset_macro[1]
                need(
                    v in declarations and not declarations[v][0].get("dimensions"),
                    "disable_width",
                    v,
                )
                # _shared verifies the cancellation cone is combinational and external.
                probe_word(v, probes)
                ds = v

            def expand(x, seen=()):
                if isinstance(x, list):
                    return [expand(v, seen) for v in x]
                if not isinstance(x, dict):
                    return x
                if (
                    x["kind"] == "SimpleSequenceExpr"
                    and x["expr"]["kind"] == "IdentifierName"
                    and x["expr"]["identifier"] in sequences
                ):
                    name = x["expr"]["identifier"]
                    seq, owner = sequences[name]
                    need(
                        set(x) == {"kind", "expr"}
                        and owner == scope[-1]
                        and name not in seen
                        and set(seq)
                        <= {
                            "kind",
                            "keyword",
                            "name",
                            "semi",
                            "seqExpr",
                            "optionalSemi",
                            "end",
                            "endBlockName",
                        },
                        "sequence_scope",
                        name,
                    )
                    return expand(seq["seqExpr"], (*seen, name))
                return {k: expand(v, seen) for k, v in x.items()}

            root = unwrap_name(expand(spec["expr"]))
            rhs = unwrap_name(root["right"]) if root["kind"] == "ImplicationPropertyExpr" else root

            def count_rep(seq):
                rep = seq["repetition"]
                count = norm(rep.get("selector", {}))
                need(
                    rep.get("op") == "*"
                    and re.fullmatch(r"[0-9]+", count)
                    and 1 <= int(count) <= 255
                    and clk[0][0] == "posedge",
                    "sequence_repetition",
                    norm(seq),
                )
                return int(count)

            def end_match(seq, next_tick=False):
                count = count_rep(seq)
                term = expression(seq["expr"])
                if count == 1 and not next_tick:
                    return term
                tag = fresh("match")
                helper = self.helper(f"prefix{count-int(not next_tick)}")
                probes.append(f"wire {tag}; {helper} {tag}i({clk[0][1]},|({ds}),|({term}),{tag});")
                return tag if next_tick else f"({tag} && ({term}))"

            if root["kind"] == "ImplicationPropertyExpr":
                need(root["op"] in ("|->", "|=>"), "implication_operator", root["op"])
                lhs = unwrap_name(root["left"])
                tail = None
                next_tick = False
                if (
                    lhs["kind"] == "DelayedSequenceExpr"
                    and "first" in lhs
                    and len(lhs["elements"]) == 1
                    and norm(lhs["elements"][0].get("delayVal")) in ("0", "1")
                ):
                    next_tick = norm(lhs["elements"][0]["delayVal"]) == "1"
                    tail = lhs["elements"][0]["expr"]
                    lhs = unwrap_name(lhs["first"])
                if lhs["kind"] == "SimpleSequenceExpr" and "repetition" in lhs:
                    trigger = end_match(lhs, next_tick)
                    if tail:
                        trigger += f" && ({expression(unwrap(tail))})"
                    tag = fresh("antecedent")
                    probes.append(f"wire {tag}=({trigger});")
                    root = dict(root, left={"kind": "IdentifierName", "identifier": tag})
            strong_seq = rhs.get("expr", {}) if rhs.get("keyword") == "strong" else {}
            elements = strong_seq.get("elements", [])
            # Complete a bounded pair retrospectively at start(A)+high.
            # Thus even overlapping requests cannot borrow an A from before
            # their own lower bound. On disable all outstanding attempts die.
            window = (
                re.fullmatch(r"(\d+) : (\d+)", norm(elements[-1].get("range")))
                if elements
                else None
            )
            if (
                window
                and strong_seq.get("kind") == "DelayedSequenceExpr"
                and "first" not in strong_seq
                and len(elements) == 2
                and norm(elements[0].get("range")) in ("0 : $", "1 : $")
                and k != "CoverPropertyStatement"
            ):
                low, high = map(int, window.groups())
                need(
                    1 <= low < high <= 253 and (root is rhs or root.get("op") in ("|->", "|=>")),
                    "sequence_bounds",
                    norm(rhs),
                )
                first, last = (expression(unwrap(el["expr"])) for el in elements)
                tag = fresh("window")
                helper = self.helper(f"prefix_window{low}_{high}")
                probes.append(
                    f"wire {tag}; {helper} {tag}i({clk[0][1]},|({ds}),|({first}),|({last}),{tag});"
                )
                delay = int(norm(elements[0]["range"])[0]) + int(root.get("op") == "|=>") + high
                rule = f"delayedresp{delay}"
                args = [
                    expression(unwrap(root["left"])) if root is not rhs else "1'b1",
                    tag,
                ]
            elif (
                strong_seq.get("kind") == "DelayedSequenceExpr"
                and "first" not in strong_seq
                and len(elements) == 2
                and norm(elements[0].get("range")) in ("0 : $", "1 : $")
                and norm(elements[1].get("delayVal")) == "1"
                and k != "CoverPropertyStatement"
            ):
                first = expression(unwrap(elements[0]["expr"]))
                last = expression(unwrap(elements[1]["expr"]), True)
                tag = fresh("match")
                helper = self.helper("prefix1")
                probes.append(f"wire {tag}; {helper} {tag}i({clk[0][1]},|({ds}),|({first}),{tag});")
                delay = int(norm(elements[0]["range"])[0]) + int(root.get("op") == "|=>") + 1
                rule = f"delayedresp{delay}"
                args = [
                    expression(unwrap(root["left"])) if root is not rhs else "1'b1",
                    f"({tag} && ({last}))",
                ]
            elif (
                strong_seq.get("kind") == "DelayedSequenceExpr"
                and "first" not in strong_seq
                and len(elements) == 1
                and "repetition" in elements[0]["expr"]
            ):
                e = elements[0]
                bounds = norm(e.get("range"))
                seq = e["expr"]
                need(
                    bounds in ("0 : $", "1 : $") and k != "CoverPropertyStatement",
                    "sequence_bounds",
                    bounds,
                )
                delay = int(bounds[0]) + int(root.get("op") == "|=>") + count_rep(seq) - 1
                rule = f"delayedresp{delay}" if delay else "resp"
                args = [
                    expression(unwrap(root["left"])) if root is not rhs else "1'b1",
                    end_match(seq),
                ]
            elif rhs["kind"] == "SimpleSequenceExpr" and "repetition" in rhs:
                count = count_rep(rhs)
                need(k != "CoverPropertyStatement", "cover_sequence", norm(rhs))
                left = expression(unwrap(root["left"])) if root is not rhs else "1'b1"
                need(root is rhs or root["op"] in ("|->", "|=>"), "sequence_pattern", norm(root))
                rule = "repeat" + ("next" if root.get("op") == "|=>" else "") + str(int(count))
                args = [left, expression(rhs["expr"])]
            else:
                rule, *args = temporal(root, expression, lambda e: expression(e, True))
            need(
                not (rule.startswith("gf") and dis),
                "disable_implication",
                "disable iff around FG/GF",
            )
            typ = "live" if sel else "cover" if k == "CoverPropertyStatement" else "fair"
            if typ == "cover":
                need(
                    (rule == "seq1" and root["kind"] == "DelayedSequenceExpr")
                    or rule == "safe"
                    and root["kind"] not in ("ImplicationPropertyExpr", "DelayedSequenceExpr")
                    and not root["kind"].endswith("PropertyExpr"),
                    "cover_sequence",
                    norm(spec["expr"]),
                )
            if clk[0][0] == "negedge":
                need(
                    rule == "safe"
                    and typ != "cover"
                    and not any(x["kind"] == "InvocationExpression" for x in nodes(spec["expr"]))
                    and not any(x.get("op") == "s_nexttime" for x in nodes(spec)),
                    "sampling_event",
                    clk,
                )
                rule = "negsafe"
            self.i += 1
            self.found += int(sel)
            prefix = " ".join(probes) + " "
            if rule == "nextstable":
                a, b, v = args
                base = PREFIX + f"hist{self.i}"
                eh = self.helper("posedge")
                clkname = clk[0][1]
                rule = "nextsafe"
                prefix += f"wire {base}t,{base}g; {eh} {base}i({clkname},{base}t,{base}g); reg [$bits({v})-1:0] {base}s,{base}p; always @(posedge {base}g) begin {base}s<={v}; if({base}t) {base}p<={base}s; end "
                args = [a, f"({b}) && ({v}=={base}p)"]
            if guard:
                need(
                    rule in ("safe", "resp", "next", "nextsafe") and typ != "cover",
                    "guarded_pattern",
                    norm(spec),
                )
                args.append(guard)
                rule = "guarded_" + rule
            age = []
            if rule in ("paramweak", "paramresp"):
                a, q, start, offset = args
                tag = fresh("delay")
                need(
                    not self.function_names.intersection(re.findall(ID, start)),
                    "sequence_bounds",
                    start,
                )
                prefix += f"localparam {tag}={start}; if ($isunknown({tag}) || {tag}<0 || {tag}>{255-offset}) __vigil_bad_delay {tag}err(); "
                args = [a, q]
                age = [f"8'({tag}+{offset})"]
                if rule == "paramweak":
                    rule = "safe"
                    args = [a, "1'b1"]
                    age = []
            h = self.helper(f"{typ}_{rule}")
            return (
                prefix
                + f"{h} {PREFIX}p{self.i}({clk[0][1]},"
                + ", ".join([*(f"|({x})" for x in [ds, *args]), *age])
                + ");"
            )

        initial_owner = {}

        def initial(n):
            checks = []
            items = n["statement"].get("items", [])
            delayed_checks = bool(items) and all(
                st["kind"] == "ImmediateAssertStatement" or norm(st) == "# 1ps ;" for st in items
            )
            # Some SRAM models initialize a private simulation image even in
            # "none" mode. Omit it only with an elaboration guard and a proof
            # that all reads are in the opposite generate branch.
            if len(items) == 1 and items[0]["kind"] == "ForLoopStatement":
                loop = re.fullmatch(
                    rf"""for \( int unsigned ({ID}) = 0 ; \1 < ({ID}) ; \1 \+\+ \) begin case \( ({ID}) \) "zeros" : ({ID}) \[ \1 \] = \{{ ({ID}) \{{ 1 'b 0 \}} \}} ; "ones" : \4 \[ \1 \] = \{{ \5 \{{ 1 'b 1 \}} \}} ; "random" : \4 \[ \1 \] = \{{ \5 \{{ \$urandom \( \) \}} \}} ; default : \4 \[ \1 \] = \{{ \5 \{{ 1 'b x \}} \}} ; endcase end""",
                    norm(items[0]),
                )
                if loop:
                    _, limit, mode, image, _ = loop.groups()
                    unused = re.findall(ID, norm(n)).count(image)
                    for v in members:
                        if v["kind"] == "DataDeclaration":
                            unused += sum(
                                isinstance(d, dict) and d.get("name") == image
                                for d in v["declarators"]
                            )
                        if (
                            v["kind"] == "IfGenerate"
                            and norm(v["condition"]) == f'{mode} == "none"'
                        ):
                            unused += re.findall(ID, norm(v.get("elseClause", {}))).count(image)
                    if (
                        unused == re.findall(ID, norm(mod)).count(image)
                        and image not in self.external_names
                        and not self.has_binds
                        and not any(
                            x["kind"] in ("WildcardPortConnection", "HierarchyInstantiation")
                            for x in nodes(mod)
                        )
                    ):
                        tag = fresh("unused_image")
                        return f"""localparam {tag}mode={mode}; localparam {tag}n={limit}; if({tag}mode!="none" || $isunknown({tag}n) || {tag}n>32'hffffffff) __vigil_observable_image {tag}();"""
            # A finite, constant permutation test. Prove the original predicate
            # by elaborating the original writes and checking the resulting bitset.
            if len(items) == 3 and items[1]["kind"] == "ForLoopStatement":
                setup, loop, check = items
                scratch = norm(setup.get("expr", {}).get("left", ""))
                if (
                    re.fullmatch(ID, scratch)
                    and scratch in declarations
                    and declarations[scratch][1] is None
                    and declarations[scratch][0]["kind"] == "LogicType"
                    and len(declarations[scratch][0].get("dimensions", [])) == 1
                    and self.source_names[scratch] == 1 + re.findall(ID, norm(items)).count(scratch)
                    and not self.implicit_connections
                    and norm(setup) == f"{scratch} = '0 ;"
                    and (
                        match := re.fullmatch(
                            rf"for \( int ({ID}) = 0 ; \1 < ({ID}) ; \1 \+\+ \) begin "
                            rf"{scratch} \[ ({ID}) \[ \1 \] \] = 1 'b 1 ; end",
                            norm(loop),
                        )
                    )
                    and check["kind"] == "ImmediateAssertStatement"
                    and norm(check["expr"]) in ("& " + scratch, "( & " + scratch + " )")
                    and self.target not in (None, check.get("label", {}).get("name"))
                    and initial_failure_action(check["action"])
                ):
                    name = fresh("perm")
                    _, limit, table = match.groups()
                    need(not {limit, table} & self.function_names, "initial_process", norm(loop))
                    return (
                        f"localparam {name}n={limit}; "
                        f"for(genvar {name}k=0; {name}k<{name}n; {name}k++) begin "
                        f"localparam {name}i={table}[{name}k]; "
                        f"if($isunknown({name}i) || {name}i<$low({scratch}) || {name}i>$high({scratch})) "
                        f"__vigil_invalid_initial bad_permutation_index(); end "
                        f"always_comb begin {norm(setup)} {norm(loop)} end "
                        f"{self.helper('exhaustive')} {name}(&{scratch});"
                    )

            def constant(expr, dtype=""):
                val = fresh("const")
                need(
                    not set(re.findall(ID, norm(expr))) & self.function_names,
                    "initial_process",
                    norm(expr),
                )
                need(
                    all(
                        x["kind"] != "InvocationExpression" or norm(x["left"]) in QUERY
                        for x in nodes(expr)
                    ),
                    "initial_process",
                    norm(expr),
                )
                checks.append(
                    f"localparam {dtype} {val} = {norm(expr)}; "
                    f"if ($isunknown({val})) __vigil_invalid_initial unknown_constant();"
                )
                return val

            def visit(v, guard):
                k = v["kind"]
                if delayed_checks and k == "TimingControlStatement" and norm(v) == "# 1ps ;":
                    self.passive_delays.add(id(v["timingControl"]))
                    return ";"
                if k == "SequentialBlockStatement":
                    need(
                        not v.keys()
                        - {"kind", "begin", "end", "blockName", "items", "endBlockName"},
                        "initial_process",
                        norm(v),
                    )
                    return (
                        "begin "
                        + text(v.get("blockName", ""))
                        + " "
                        + " ".join(visit(x, guard) for x in v.get("items", []))
                        + " end "
                        + text(v.get("endBlockName", ""))
                    )
                if k == "ConditionalStatement":
                    cond = v["predicate"].get("conditions", [])
                    need(
                        len(cond) == 1 and set(cond[0]) == {"kind", "expr"},
                        "initial_process",
                        norm(v),
                    )
                    test = constant(cond[0]["expr"])
                    body = f"if ({test}) " + visit(v["statement"], f"({guard} && {test})")
                    if "elseClause" in v:
                        body += " else " + visit(v["elseClause"]["clause"], f"({guard} && !{test})")
                    return body
                if k == "ImmediateAssumeStatement":
                    action = v.get("action", {})
                    need(
                        passive_action(action, self.function_names)
                        and action.get("statement", {"kind": "EmptyStatement"}).get("kind")
                        == "EmptyStatement",
                        "assertion_action",
                        norm(v),
                    )
                    test = constant(v["expr"])
                    checks.append(
                        f"if({guard} && !{test}) __vigil_invalid_initial false_assumption();"
                    )
                    return ";"
                if k == "ImmediateAssertStatement":
                    need(
                        self.target not in (None, v.get("label", {}).get("name")),
                        "procedural_assertion",
                        norm(v),
                    )
                    need(initial_failure_action(v["action"]), "assertion_action", norm(v))
                    if delayed_checks and passive_action(v["action"]):
                        # The connectivity macro is an unselected diagnostic
                        # over a mutable scalar, not a constant parameter check.
                        expr = v["expr"]
                        if expr["kind"] == "ParenthesizedExpression":
                            expr = expr["expression"]
                        match = re.fullmatch(rf"({ID}) === 1 'b 1 \|\| ! {ID}", norm(expr))
                        if (
                            match
                            and match[1] in declarations
                            and declarations[match[1]][1] is None
                            and not self.function_names.intersection(re.findall(ID, norm(expr)))
                        ):
                            return ";"
                    test = constant(v["expr"])
                    checks.append(
                        f"if ({guard} && !{test}) __vigil_invalid_initial failed_assertion();"
                    )
                    return ";"
                if k == "ExpressionStatement":
                    e = v["expr"]
                    if (
                        e["kind"] == "AssignmentExpression"
                        and e["left"]["kind"] == "IdentifierName"
                    ):
                        lhs = norm(e["left"])
                        need(initial_owner.setdefault(lhs, id(n)) == id(n), "initial_race", lhs)
                        val = constant(e["right"], f"type({lhs})")
                        return f"{lhs} = {val};"
                    if norm(e.get("left", e)).split(" ")[0] in (
                        "$fatal",
                        "$error",
                        "$info",
                        "$warning",
                        "$display",
                        "$stop",
                    ) and e["kind"] in ("InvocationExpression", "SystemName"):
                        # Require the entire action unreachable, including argument evaluation.
                        checks.append(f"if ({guard}) __vigil_invalid_initial active_diagnostic();")
                        return ";"
                if k == "EmptyStatement":
                    return ";"
                raise Unsupported("initial_process", norm(v)[:180])

            body = visit(n["statement"], "1'b1")
            return " ".join(checks) + " initial " + body

        # Observe the RHS *at the assignment site*, before two-state coercion.
        # Only one such assignment can execute on any path; an untaken branch
        # supplies a known zero to the proof, not an assumption on the DUT.
        temp_blocks = {}
        temp_writes = {}
        for proc in (x for x in members if x["kind"] == "AlwaysCombBlock"):
            for block in (
                x for x in nodes(proc["statement"]) if x["kind"] == "SequentialBlockStatement"
            ):
                items = block.get("items", [])
                for pos, decl in enumerate(items):
                    if (
                        decl["kind"] != "DataDeclaration"
                        or not (
                            decl["type"]["kind"] == "IntType"
                            or (
                                symbolic(self.m)
                                and norm(decl["type"]) == "bit"
                                and block is proc["statement"]
                                and not decl.get("modifiers")
                            )
                        )
                        or len(decl["declarators"]) != 1
                    ):
                        continue
                    dv = decl["declarators"][0]
                    sig = dv.get("name", "")
                    if set(dv) != {"kind", "name"} or sig in self.external_names:
                        continue

                    def assigns(st):
                        k = st.get("kind")
                        if k == "SequentialBlockStatement":
                            return len(st.get("items", [])) == 1 and assigns(st["items"][0])
                        if k == "ConditionalStatement":
                            return (
                                sig not in re.findall(ID, norm(st["predicate"]))
                                and assigns(st["statement"])
                                and assigns(st.get("elseClause", {}).get("clause", {}))
                            )
                        e = st.get("expr", {})
                        return (
                            k == "ExpressionStatement"
                            and e.get("kind") == "AssignmentExpression"
                            and norm(e["left"]) == sig
                            and sig not in re.findall(ID, norm(e["right"]))
                        )

                    first = next(
                        (x for x in items[pos + 1 :] if sig in re.findall(ID, norm(x))), {}
                    )
                    if not assigns(first) or self.function_names.intersection(
                        re.findall(ID, norm(block))
                    ):
                        continue
                    writes = {id(x) for x in nodes(first) if x["kind"] == "ExpressionStatement"}
                    if any(
                        x["kind"]
                        in ("InvocationExpression", "HierarchyInstantiation", "AliasStatement")
                        or (
                            x["kind"].endswith("AssignmentExpression")
                            and sig in re.findall(ID, norm(x["left"]))
                            and id(x)
                            not in {id(st["expr"]) for st in nodes(first) if id(st) in writes}
                        )
                        or ("increment" in x["kind"].lower() or "decrement" in x["kind"].lower())
                        and sig in re.findall(ID, norm(x))
                        for x in nodes(block)
                    ):
                        continue
                    if decl["type"]["kind"] == "BitType":
                        # A static declaration initializer can run before the
                        # process, even if its text follows the assignment.
                        if any(
                            v["kind"] == "EqualsValueClause" and sig in re.findall(ID, norm(v))
                            for v in nodes(block)
                        ):
                            continue
                        bit_params.add(id(decl["type"]))
                        dtype = "logic"
                    else:
                        self.int_temporaries.add(id(decl))
                        dtype = "logic " + decl["type"].get("signing", "signed") + " [31:0]"
                    tag = fresh("local_rhs")
                    temp_blocks.setdefault(id(proc), []).append((tag, dtype))
                    temp_writes.update({w: tag for w in writes})

        if symbolic(self.m):
            need(
                bit_candidates <= bit_params,
                "two_state_local",
                "uncertified combinational bit local",
            )

        def transform(n):
            if isinstance(n, list):
                return " ".join(map(transform, n))
            if not isinstance(n, dict):
                return n
            k = n["kind"]
            if id(n) in zero_defaults:
                return text(n) + " = 1'b0"
            if id(n) in self.enum_wires:
                return " ".join([text(n), *sorted(self.enum_wires[id(n)])])
            if id(n) in temp_blocks:
                prefix = []
                defaults = []
                for tag, dtype in temp_blocks[id(n)]:
                    prefix.append(f"{dtype} {tag};")
                    probe_word(tag, prefix)
                    defaults.append(f"{tag}=0;")
                return (
                    " ".join(prefix)
                    + " always_comb begin "
                    + " ".join(defaults)
                    + " "
                    + transform(n["statement"])
                    + " end"
                )
            if id(n) in temp_writes:
                tag = temp_writes[id(n)]
                e = n["expr"]
                return f"begin {tag}=({transform(e['right'])}); {norm(e['left'])}={tag}; end"
            if id(n) in rtl_calls:
                return rtl_calls[id(n)]
            if k in ("GenerateBlock", "LoopGenerate"):
                scope.append(id(n))
                saved_lexical, saved_shadows, saved_sequences = (
                    lexical.copy(),
                    shadows.copy(),
                    sequences.copy(),
                )
                if k == "LoopGenerate":
                    name = n["identifier"]
                    lexical.pop(name, None)
                    shadows.add(name)
                else:
                    enter(n.get("members", []))
                saved = declarations.copy()
                record_members(n.get("members", []))
                try:
                    return " ".join(transform(v) for key, v in n.items() if key != "kind")
                finally:
                    declarations.clear()
                    declarations.update(saved)
                    scope.pop()
                    for dest, old in (
                        (lexical, saved_lexical),
                        (shadows, saved_shadows),
                        (sequences, saved_sequences),
                    ):
                        dest.clear()
                        dest.update(old)
            if k == "FunctionDeclaration":
                name = norm(n["prototype"]["name"])
                if (mod["header"]["name"], name) in self.total_functions:
                    ref = deepcopy(n)
                    ref["prototype"]["returnType"] = {"kind": "LogicType", "keyword": "logic"}
                    ref["prototype"]["name"]["identifier"] = PREFIX + "return_" + name
                    ref.pop("endBlockName", None)
                    checks = []
                    for sym in sorted(self.function_constants[mod["header"]["name"], name]):
                        tag = fresh("fn_const")
                        checks.append(
                            f"localparam {tag}={sym}; if($isunknown({tag})) __vigil_unknown_function_constant {tag}check();"
                        )
                    return " ".join([*checks, text(n), text(ref)])
                # Move enum traversal, not the membership check, to elaboration.
                match = re.fullmatch(
                    rf"function automatic logic ({ID}) \( ({ID}) ({ID}) \) ; logic ({ID}) = 1 'b 0 ; for \( int ({ID}) = 0 , \2 ({ID}) = \6 \. first \( \) ; \5 < \6 \. num \( \) ; \5 \+= 1 , \6 = \6 \. next \( \) \) begin \4 \|= \( \3 === \6 \) ; end return ~ \4 ; endfunction",
                    norm(n),
                )
                if match:
                    fn, dt, arg, _, _, _ = match.groups()
                    tag = fresh("enum")
                    return (
                        f"localparam {dt} {tag}seed={dt}'(0); localparam {dt} {tag}first={tag}seed.first(); "
                        f"function automatic {dt} {tag}item(int i); {dt} t={tag}first; repeat(i) t=t.next(); return t; endfunction "
                        f"function automatic logic [({tag}seed.num()*$bits({dt}))-1:0] {tag}table(); "
                        f"for(int i=0;i<{tag}seed.num();i++) {tag}table[i*$bits({dt})+:$bits({dt})]={tag}item(i); endfunction "
                        f"localparam {tag}values={tag}table(); function automatic logic {fn}({dt} {arg}); logic hit=0; "
                        f"for(int i=0;i<{tag}seed.num();i++) hit |= ({arg} === {tag}values[i*$bits({dt})+:$bits({dt})]); return ~hit; endfunction"
                    )
            if k == "InitialBlock":
                return initial(n)
            if k == "SequenceDeclaration":
                return ""  # remaining references are checked before elaboration
            if k == "AttributeInstance":
                return ""
            if k == "CaseStatement":
                # Strip unique/unique0/priority so read_slang never emits full_case/parallel_case X folding.
                return " ".join(
                    transform(v) for key, v in n.items() if key not in ("kind", "uniqueOrPriority")
                )
            if k == "AlwaysCombBlock":
                st = n["statement"]
                stmts = st.get("items", [st])
                if len(stmts) == 1 and stmts[0]["kind"] == "CaseStatement":
                    case = stmts[0]
                    fallback = [x for x in case["items"] if x["kind"] == "DefaultCaseItem"]
                    rhs = fallback[0]["clause"].get("expr", {}).get("right", {}) if fallback else {}
                    if (
                        rhs.get("literal", "").lower() == "'x"
                        and case["expr"]["kind"] == "IdentifierName"
                    ):
                        select_probes = []
                        probe_word(norm(case["expr"]), select_probes, "leaf")
                        tests = []
                        for item in case["items"]:
                            if item is fallback[0]:
                                continue
                            for e in item.get("expressions", []):
                                if e == ",":
                                    continue
                                need(
                                    e["kind"]
                                    in ("IntegerLiteralExpression", "IntegerVectorExpression")
                                    and not XZ.search(norm(e)),
                                    "four_state_literal",
                                    norm(e),
                                )
                                tests.append(f"({norm(case['expr'])} == {norm(e)})")
                        need(tests, "four_state_literal", norm(case))
                        clean = deepcopy(case)
                        for item in clean["items"]:
                            if item["kind"] == "DefaultCaseItem":
                                item["clause"]["expr"]["right"]["literal"] = "'0"
                        return (
                            " ".join(select_probes)
                            + " "
                            + f"{self.helper('exhaustive')} {fresh('table')}({' || '.join(tests)}); always_comb "
                            + transform(clean)
                        )
                if stmts and all(x["kind"] == "ImmediateAssumeStatement" for x in stmts):
                    env = []
                    for assumption in stmts:
                        need(
                            passive_action(assumption.get("action", {})),
                            "assertion_action",
                            norm(assumption),
                        )
                        self.i += 1
                        env.append(
                            f'{self.helper("invariant")} {PREFIX}env{self.i}(|({atom(assumption["expr"])}));'
                        )
                    return " ".join(env)
            if k == "ImmediateAssertStatement" and self.target not in (
                None,
                n.get("label", {}).get("name"),
            ):
                need(
                    passive_action(n.get("action", {}), self.function_names),
                    "assertion_action",
                    norm(n),
                )
                return ";"
            if k in ("DefaultDisableDeclaration", "ClockingDeclaration", "PropertyDeclaration"):
                need(any(n is x for x in members), "nested_property_scope", norm(n)[:120])
                return ""
            if k == "ConcurrentAssertionMember":
                r = assertion(n["statement"])
                need(r is not None, "source_cover", "concurrent cover not in lowering grammar")
                return r
            if (
                k in ("AlwaysBlock", "AlwaysFFBlock")
                and n["statement"]["kind"] == "TimingControlStatement"
            ):
                tc = n["statement"]
                if norm(tc["timingControl"]) in ("@ *", "@ ( * )"):
                    return "always @* " + transform(tc["statement"])
                ev = timing(tc["timingControl"])
                self.i += 1
                idx = self.i
                wires = []
                instances = []
                extras = []
                for j, (edge, sig) in enumerate(ev):
                    h = self.helper(edge)
                    t = f"{PREFIX}t{idx}_{j}"
                    g = t + "g"
                    wires.append(t)
                    instances.append(f"wire {t},{g}; {h} {t}i({sig},{t},{g});")

                def stmt(v, stack=(), guard=None):
                    if isinstance(v, list):
                        return " ".join(stmt(x, stack, guard) for x in v)
                    if not isinstance(v, dict):
                        return v
                    sk = v["kind"]
                    if id(v) in rtl_calls:
                        return rtl_calls[id(v)]
                    if sk == "CaseStatement" and all(
                        c["clause"]["kind"] == "ImmediateAssertStatement"
                        and self.target not in (None, c["clause"].get("label", {}).get("name"))
                        and passive_action(c["clause"]["action"])
                        for c in v["items"]
                    ):
                        # Nothing executes in any arm. Do not elide a side-effecting selector.
                        need(
                            all(
                                x["kind"] != "InvocationExpression"
                                or norm(x["left"])
                                in ("$past", "$stable", "$rose", "$changed", "$fell")
                                for x in nodes(v["expr"])
                            )
                            and all(
                                x["kind"] != "SystemName"
                                or norm(x) in ("$past", "$stable", "$rose", "$changed", "$fell")
                                for x in nodes(v["expr"])
                            )
                            and not self.function_names.intersection(re.findall(ID, norm(v)))
                            and not any(
                                x["kind"] in ("InvocationExpression", "SystemName")
                                for c in v["items"]
                                for x in nodes(c.get("expressions", []))
                            )
                            and all(
                                re.fullmatch(r"[\w$'\s()\[\].]+", norm(e))
                                for c in v["items"]
                                for e in c.get("expressions", [])
                                if isinstance(e, dict)
                            )
                            and re.fullmatch(r"[\w$'\s()\[\].]+", norm(v["expr"])),
                            "procedural_case",
                            norm(v),
                        )
                        return ";"
                    if sk == "ConditionalStatement" and any(
                        x["kind"]
                        in (
                            "AssumePropertyStatement",
                            "AssertPropertyStatement",
                            "ImmediateAssumeStatement",
                            "ImmediateCoverStatement",
                        )
                        for x in nodes(v)
                    ):
                        need(
                            all(
                                x["kind"]
                                not in (
                                    "AssignmentExpression",
                                    "DataDeclaration",
                                    "PackageImportDeclaration",
                                )
                                for x in nodes(tc["statement"])
                            ),
                            "procedural_guard_frame",
                            norm(v)[:100],
                        )
                        conditions = v["predicate"].get("conditions", [])
                        need(
                            len(conditions) == 1
                            and set(conditions[0]) == {"kind", "expr"}
                            and set(v)
                            <= {
                                "kind",
                                "ifKeyword",
                                "openParen",
                                "predicate",
                                "closeParen",
                                "statement",
                                "elseClause",
                            },
                            "procedural_guard",
                            norm(v)[:100],
                        )
                        pred = atom(conditions[0]["expr"])
                        need(
                            not self.function_names.intersection(re.findall(ID, pred)),
                            "procedural_guard",
                            pred,
                        )
                        parent = guard or "1'b1"
                        body = f"if ({pred}) " + stmt(
                            v["statement"], stack, f"(({parent}) && ({pred}))"
                        )
                        if "elseClause" in v:
                            body += " else " + stmt(
                                v["elseClause"]["clause"], stack, f"(({parent}) && !({pred}))"
                            )
                        return body
                    if sk.endswith(
                        (
                            "AssertStatement",
                            "PropertyStatement",
                            "AssumeStatement",
                            "CoverStatement",
                        )
                    ):
                        if (
                            sk == "AssertPropertyStatement"
                            and (
                                self.target is None or v.get("label", {}).get("name") == self.target
                            )
                            or sk
                            in (
                                "AssumePropertyStatement",
                                "ImmediateAssumeStatement",
                                "ImmediateCoverStatement",
                                "RestrictPropertyStatement",
                                "CoverPropertyStatement",
                            )
                        ):
                            need(
                                all(x == "SequentialBlockStatement" for x in stack),
                                "procedural_activation",
                                norm(v)[:200],
                            )
                        r = assertion(v, tc["timingControl"], guard)
                        need(r is not None, "procedural_cover", norm(v)[:200])
                        extras.append(r)
                        return ";"
                    if sk == "AttributeInstance":
                        return ""
                    if sk == "CaseStatement":
                        return " ".join(
                            stmt(x, stack + (sk,), guard)
                            for key, x in v.items()
                            if key not in ("kind", "uniqueOrPriority")
                        )
                    return " ".join(
                        stmt(x, stack + (sk,), guard) for key, x in v.items() if key != "kind"
                    )

                need(
                    not any(
                        x["kind"]
                        in (
                            "ReturnStatement",
                            "DisableStatement",
                            "TimingControlStatement",
                            "EventTriggerStatement",
                        )
                        for x in nodes(tc["statement"])
                    ),
                    "process_control",
                    norm(tc)[:150],
                )
                cfg = self.m.initialization
                if cfg["kind"] == "reset":
                    for q, rhs in constant_reset_writes(tc["statement"], ev, cfg, mod):
                        reset = cfg["signal"]
                        tag = fresh("reset")
                        instances.append(
                            f"localparam type({q}) {tag}v={rhs}; "
                            f"if ($bits({reset})==1 && !$isunknown({tag}v)) for(genvar {tag}i=0; {tag}i<$bits({q}); {tag}i++) "
                            f"begin : {tag}gen wire [$bits({q})-1:0] {tag}q={q}; "
                            f"{self.helper('reset_bit')} {tag}cert({tag}q[{tag}i],{reset},{g}); end"
                        )
                body = stmt(tc["statement"])
                if any(extras):
                    need(
                        not any(
                            x["kind"]
                            in ("DataDeclaration", "ParameterDeclaration", "TypedefDeclaration")
                            for x in nodes(tc["statement"])
                        ),
                        "procedural_local_scope",
                        norm(tc)[:120],
                    )
                return (
                    " ".join(instances + extras)
                    + f' always @(posedge {g}) if ({" || ".join(wires)}) {body}'
                )
            if k.endswith(
                ("PropertyStatement", "AssertStatement", "AssumeStatement", "CoverStatement")
            ) or k in ("ExpectPropertyStatement", "ImmediateAssertionMember"):
                raise Unsupported("assertion_context", norm(n)[:220])
            if k == "BitType" and id(n) in bit_decls and symbolic(self.m):
                return re.sub(r"^bit\b", "logic", text(n))
            parts = []
            for key, value in n.items():
                if key == "kind":
                    continue
                part = transform(value)
                if (
                    key in ("block", "clause")
                    and isinstance(value, dict)
                    and value["kind"]
                    in (
                        "InitialBlock",
                        "ConcurrentAssertionMember",
                        "AlwaysBlock",
                        "AlwaysFFBlock",
                        "AlwaysCombBlock",
                    )
                ):
                    # A single generate item may expand to several module items.
                    # Keep every proof helper AND the adapted process in that branch.
                    part = "begin " + part + " end"
                parts.append(part)
            return " ".join(parts)

        result = (
            transform(mod["header"])
            + "\n"
            + "\n".join(
                " ".join([*certificates.get(id(member), []), transform(member)])
                for member in members
            )
        )
        for path in sorted(self.frozen.get(mod["header"]["name"], ())):
            tag = fresh("frozen")
            result += (
                f"\nwire [$bits({path})-1:0] {tag}; assign {path}={tag}; "
                f"for (genvar {tag}k=0;{tag}k<$bits({path});{tag}k++) begin : {tag}gen "
                f"{self.helper('frozen_bit')} {tag}drv({tag}[{tag}k]); end"
            )
        for name in sorted(self.floating):
            if mod["header"]["name"] == self.m.top:
                result += f"\n{self.helper('stored_bit')} {fresh('storage')}({name});"
        for name in sorted(self.symbols.get(mod["header"]["name"], ())):
            tag = fresh("sym")
            result += (
                f"\nwire [$bits({name})-1:0] {tag}; assign {name}={tag}; "
                f"for(genvar {tag}k=0; {tag}k<$bits({name}); {tag}k++) begin : {tag}gen "
                f"{self.helper('symbol_bit')} {tag}drv({tag}[{tag}k]); end"
            )
        end = "endinterface" if mod["kind"] == "InterfaceDeclaration" else "endmodule"
        return result + "\n" + end + "\n"


def symbolic(m):
    return (
        m.initialization["kind"] == "symbolic"
        or m.initialization.get("uninitialized") == "symbolic_bits"
    )


def loop_indices(member, roots):
    """Prove a local index is overwritten before every read; no escaped storage."""
    for scope in nodes(member):
        if scope["kind"] not in ("SequentialBlockStatement", "ModuleDeclaration"):
            continue
        items = scope.get("items", scope.get("members", []))
        for decl in items:
            ds = decl.get("declarators", [])
            if (
                decl["kind"] != "DataDeclaration"
                or decl["type"]["kind"] != "IntType"
                or len(ds) != 1
                or set(ds[0]) != {"kind", "name"}
            ):
                continue
            name = ds[0]["name"]
            if scope is member and (
                name in re.findall(ID, norm(member["header"]))
                or not any(
                    st["kind"] == "AlwaysCombBlock" and name in re.findall(ID, norm(st))
                    for st in items
                )
            ):
                continue
            if any(
                x.get("separator") == "."
                and (
                    x["right"].get("identifier") == name
                    if scope is not member and x["right"]["kind"] == "IdentifierSelectName"
                    else name in re.findall(ID, norm(x["right"]))
                )
                or x["kind"] == "WildcardPortConnection"
                and scope is member
                for x in nodes(roots)
            ):
                continue
            for loop in nodes(items):
                if loop["kind"] != "ForLoopStatement":
                    continue
                if scope is member and not any(
                    st["kind"] == "AlwaysCombBlock" and any(n is loop for n in nodes(st))
                    for st in items
                ):
                    continue
                # In a sequential block the unconditional for initializer also
                # dominates uses following the loop (including after a break).
                uses = (
                    items[: items.index(loop)]
                    if scope["kind"] == "SequentialBlockStatement" and loop in items
                    else None
                )
                # A known initializer/step proves a known index only if
                # no body/epilogue write or by-reference call can change it.
                if scope is not member:
                    controls = {
                        id(v) for part in ("initializers", "steps") for v in nodes(loop[part])
                    }
                    if any(
                        x["kind"] == "InvocationExpression"
                        and not (norm(x["left"]) in ("$error", "$warning", "$info", "$display")
                                 and all(p == "," or isinstance(p, dict) and p["kind"] == "OrderedArgument"
                                         and unwrap(p["expr"])["kind"] == "StringLiteralExpression"
                                         for p in x.get("arguments", {}).get("parameters", [])))
                        or id(x) not in controls
                        and (
                            x["kind"].endswith("AssignmentExpression")
                            and name in re.findall(ID, norm(x["left"]))
                            and not (
                                x["left"]["kind"] == "IdentifierSelectName"
                                and x["left"]["identifier"] != name
                            )
                            or (
                                "increment" in x["kind"].lower() or "decrement" in x["kind"].lower()
                            )
                            and name in re.findall(ID, norm(x))
                        )
                        for x in nodes(items)
                    ):
                        continue
                if (
                    re.fullmatch(rf"{re.escape(name)} = [0-9]+", norm(loop["initializers"]))
                    and norm(loop["steps"]) in (name + " ++", name + " --")
                    and not any(x["kind"] == "InvocationExpression" for x in nodes(loop))
                    and (
                        uses is not None
                        and re.findall(ID, norm(uses)).count(name) == 1
                        or re.findall(ID, norm(items)).count(name)
                        == 1 + re.findall(ID, norm(loop)).count(name)
                    )
                ):
                    yield id(decl)


def expose_enum_values(adapter, roots, units):
    # read_slang cannot lower a hierarchical EnumValue in a comparison.
    # Expose an identically typed wire in the enum's *declaring instance*;
    # never guess the encoding from the spelling or ordinal of a member.
    enums = {}
    for unit in units:
        if unit["kind"] != "ModuleDeclaration":
            continue
        for td in unit.get("members", []):
            if (
                td["kind"] == "TypedefDeclaration"
                and td["type"]["kind"] == "EnumType"
                and not td.get("dimensions")
            ):
                for v in td["type"]["members"]:
                    if isinstance(v, dict) and set(v) <= {
                        "kind",
                        "name",
                        "initializer",
                    }:
                        enums.setdefault((unit["header"]["name"], v["name"]), td)
    instances = {}
    for inst in nodes(roots):
        if inst["kind"] == "HierarchyInstantiation":
            for i in inst["instances"]:
                if isinstance(i, dict) and "decl" in i:
                    instances.setdefault(i["decl"]["name"], set()).add(inst["type"])
    functions = {
        norm(x["prototype"]["name"]) for x in nodes(roots) if x["kind"] == "FunctionDeclaration"
    }
    for expr in nodes(roots):
        if expr["kind"] in ("EqualityExpression", "InequalityExpression"):
            operands = [expr["left"], expr["right"]]
        elif expr["kind"] == "InsideExpression":
            operands = expr["ranges"]["valueRanges"]
        else:
            continue
        enum_set = []
        for ref in operands:
            if not isinstance(ref, dict) or ref.get("separator") != ".":
                continue
            leaf = ref["right"]
            base = ref["left"]
            if base.get("separator") == ".":
                base = base["right"]
            types = instances.get(base.get("identifier"), set())
            if len(types) != 1 or leaf["kind"] != "IdentifierName":
                continue
            member = leaf["identifier"]
            td = enums.get((next(iter(types)), member))
            if td:
                alias = PREFIX + "enum_value_" + member
                adapter.enum_wires.setdefault(id(td), set()).add(
                    f"wire {td['name']} {alias}={member};"
                )
                leaf["identifier"] = alias
                enum_set.append((id(td), norm(ref["left"])))
                if expr["kind"] == "InsideExpression":
                    adapter.enum_wires[id(td)].add(
                        f"if ($isunknown({member})) __vigil_unknown_enum {alias}_check();"
                    )
        if (
            expr["kind"] == "InsideExpression"
            and len(set(enum_set)) == 1
            and len(enum_set) == sum(isinstance(v, dict) for v in operands)
            and not functions.intersection(re.findall(ID, norm(expr["expr"])))
            and re.fullmatch(rf"{ID}(?: \. {ID})+", norm(expr["expr"]))
        ):
            # With homogeneous known RHS values, inside's wildcard equalities
            # are ordinary ==. Repeat only a side-effect-free signal read.
            lhs = expr["expr"]
            comparisons = [
                dict(kind="EqualityExpression", left=lhs, operatorToken="==", right=v)
                for v in operands
                if isinstance(v, dict)
            ]
            result = comparisons[0]
            for other in comparisons[1:]:
                result = dict(
                    kind="LogicalOrExpression",
                    left=result,
                    operatorToken="||",
                    right=other,
                )
            expr.clear()
            expr.update(
                kind="ParenthesizedExpression",
                openParen="(",
                expression=result,
                closeParen=")",
            )


def prepare_declarations(adapter: Adapter, roots: list[dict]) -> None:
    units = [mbr for root in roots for mbr in root.get("members", [root])]
    expose_enum_values(adapter, roots, units)
    adapter.has_binds = any(x["kind"] == "BindDirective" for x in nodes(roots))
    adapter.external_names = {
        v.get("identifier")
        for x in nodes(roots)
        if x.get("separator") == "."
        for v in nodes(x["right"])
    }
    adapter.source_names = Counter(re.findall(ID, norm(roots) + " " + str(adapter.m)))
    adapter.implicit_connections = any(x["kind"] == "WildcardPortConnection" for x in nodes(roots))
    declared_names = Counter(x["name"] for x in nodes(roots) if isinstance(x.get("name"), str))
    # Resolve only explicitly package-qualified homogeneous packed types.
    for pkg in (u for u in units if u["kind"] == "PackageDeclaration"):
        for td in pkg.get("members", []):
            if td["kind"] != "TypedefDeclaration" or td.get("dimensions"):
                continue
            ty = td["type"]
            if (
                ty["kind"] == "EnumType"
                and ty.get("baseType", {}).get("kind") == "LogicType"
                or ty["kind"] == "StructType"
                and ty.get("packed") == "packed"
                and all(
                    field["type"]["kind"] == "LogicType"
                    and not any(
                        "dimensions" in v or "initializer" in v
                        for v in field["declarators"]
                        if isinstance(v, dict)
                    )
                    for field in ty["members"]
                )
            ):
                adapter.packed4_types.add(pkg["header"]["name"] + " :: " + td["name"])
                if declared_names[td["name"]] == 1:
                    adapter.packed4_types.add(td["name"])
    function_counts = Counter(
        norm(n["prototype"]["name"]) for n in nodes(roots) if n["kind"] == "FunctionDeclaration"
    )
    # A static subroutine frame is observable via hierarchical references. Only
    # change lifetime when *every* use is a call in one sequential process,
    # all inputs are freshly copied in, and the sole statement is a pure return.
    for unit in (u for u in units if u["kind"] == "ModuleDeclaration"):
        calls = [
            Counter(norm(n["left"]) for n in nodes(block) if n["kind"] == "InvocationExpression")
            for block in unit.get("members", [])
            if block["kind"] == "AlwaysCombBlock"
        ]
        for fn in unit.get("members", []):
            if fn["kind"] != "FunctionDeclaration":
                continue
            proto = fn["prototype"]
            name = norm(proto["name"])
            items = fn.get("items", [])
            if (
                "lifetime" in proto
                or function_counts[name] != 1
                or len(items) != 1
                or items[0]["kind"] != "ReturnStatement"
                or not any(c[name] and adapter.source_names[name] == c[name] + 1 for c in calls)
            ):
                continue
            args = [v for v in proto.get("portList", {}).get("ports", []) if isinstance(v, dict)]
            if not args or not all(
                v.get("direction") == "input"
                and v.get("dataType", {}).get("kind") == "LogicType"
                and set(v["declarator"]) == {"kind", "name"}
                for v in args
            ):
                continue
            names = {v["declarator"]["name"] for v in args}
            if all(
                x["kind"]
                in (
                    "IntegerLiteralExpression",
                    "ParenthesizedExpression",
                    "IdentifierName",
                    "IdentifierSelectName",
                    "ConcatenationExpression",
                    "ElementSelect",
                    "BitSelect",
                    "SimpleRangeSelect",
                    "BinaryAndExpression",
                    "BinaryOrExpression",
                    "BinaryXorExpression",
                )
                and ("identifier" not in x or x["identifier"] in names)
                for x in nodes(items[0]["returnValue"])
            ):
                fn["prototype"] = {
                    "kind": proto["kind"],
                    "keyword": proto["keyword"],
                    "lifetime": "automatic",
                    **proto,
                }
    adapter.function_names = set(function_counts)
    # Conservative name reachability: only package subroutines, after original
    # elaboration. Count references in types/attributes/RTL, not just calls.
    funcs = [
        (pkg, fn)
        for pkg in units
        if pkg["kind"] in ("ModuleDeclaration", "PackageDeclaration")
        for fn in pkg.get("members", [])
        if fn["kind"] == "FunctionDeclaration"
        and (pkg["kind"] == "PackageDeclaration" or fn["prototype"].get("lifetime") == "automatic")
    ]
    by_id = {id(fn): norm(fn["prototype"]["name"]) for _, fn in funcs}

    def tokens(n):
        if id(n) in by_id:
            return set()
        if isinstance(n, dict):
            if (
                n.get("kind") == "AssertPropertyStatement"
                and adapter.target is not None
                and n.get("label", {}).get("name") != adapter.target
                and passive_action(n.get("action", {}))
            ):
                return set()
            return set().union(*(tokens(v) for k, v in n.items() if k != "kind"))
        if isinstance(n, list):
            return set().union(*(tokens(v) for v in n))
        return set(re.findall(ID, str(n)))

    used = tokens(roots) | tokens(adapter.m.parameters)
    while True:
        refs = set().union(
            *(set(re.findall(ID, norm(fn))) for _, fn in funcs if by_id[id(fn)] in used)
        )
        if refs <= used:
            break
        used |= refs
    for pkg, fn in funcs:
        if by_id[id(fn)] not in used:
            pkg["members"].remove(fn)
    for unit in units:
        if unit["kind"] not in ("ModuleDeclaration", "PackageDeclaration"):
            continue
        for fn in unit.get("members", []):
            if fn["kind"] != "FunctionDeclaration":
                continue
            proto = fn["prototype"]
            ports = proto.get("portList", {}).get("ports", [])
            if (
                proto.get("lifetime") != "automatic"
                or len(ports) != 1
                or ports[0].get("direction", "input") != "input"
            ):
                continue
            items = fn.get("items", [])
            if len(items) != 1 or items[0]["kind"] != "ReturnStatement":
                continue
            try:
                atom(items[0]["returnValue"])
            except Unsupported:
                continue
            # No indirect reads (parameterless function calls look like names).
            names = {x.get("identifier") for x in nodes(items) if x["kind"] == "IdentifierName"}
            body = items[0]["returnValue"]
            if any(
                not (
                    x["kind"]
                    in (
                        "IdentifierName",
                        "IntegerLiteralExpression",
                        "IntegerVectorExpression",
                        "UnbasedUnsizedLiteralExpression",
                        "ParenthesizedExpression",
                    )
                    or {"left", "operatorToken", "right"} == x.keys() - {"kind"}
                    or {"operatorToken", "operand"} == x.keys() - {"kind"}
                )
                for x in nodes(body)
            ):
                continue
            # Only constants actually declared at this lexical level qualify.
            params = [
                x
                for x in [
                    *(v.get("parameter", v) for v in unit.get("members", [])),
                    *nodes(unit["header"]),
                ]
                if x["kind"] in ("ParameterDeclaration", "LocalParameterDeclaration")
            ]
            enums = [
                x["type"]
                for x in unit.get("members", [])
                if x["kind"] == "TypedefDeclaration" and x.get("type", {}).get("kind") == "EnumType"
            ]
            constants = {
                x["name"]
                for dcl in params + enums
                for x in dcl.get("declarators", dcl.get("members", []))
                if isinstance(x, dict) and x["kind"] == "Declarator"
            }
            if (
                names <= constants | {ports[0]["declarator"]["name"]}
                and sum(
                    x["kind"] == "FunctionDeclaration"
                    and norm(x["prototype"]["name"]) == norm(proto["name"])
                    for x in nodes(unit)
                )
                == 1
            ):
                name = norm(proto["name"])
                if unit["kind"] == "ModuleDeclaration" and function_counts[name] != 1:
                    continue
                owner = unit["header"]["name"]
                if unit["kind"] == "PackageDeclaration" and function_counts[name] == 1:
                    adapter.pure.add(name)
                adapter.pure.add(
                    f"{owner} :: {name}" if unit["kind"] == "PackageDeclaration" else (owner, name)
                )
    # Return-only value functions have no retained frame, even when the
    # default lifetime is static. Certify the un-narrowed return at every call.
    qualified_constants = {
        u["header"]["name"] + " :: " + d["name"]
        for u in units
        if u["kind"] == "PackageDeclaration"
        for v in u.get("members", [])
        for p in (v.get("parameter", v.get("type", v)),)
        if p["kind"] in ("LocalParameterDeclaration", "ParameterDeclaration", "EnumType")
        for d in p.get("declarators", p.get("members", []))
        if isinstance(d, dict)
    }
    for unit in (u for u in units if u["kind"] == "ModuleDeclaration"):
        owner = unit["header"]["name"]
        for fn in unit.get("members", []):
            if fn["kind"] != "FunctionDeclaration":
                continue
            proto = fn["prototype"]
            name = norm(proto["name"])
            ports = proto.get("portList", {}).get("ports", [])
            if (
                norm(proto.get("returnType")) not in ("logic", "bit")
                or function_counts[name] != 1
                or not ports
            ):
                continue
            formals = [p for p in ports if isinstance(p, dict)]
            if not all(
                p.get("direction", "input") == "input"
                and set(p["declarator"]) == {"kind", "name"}
                and "ref" not in norm(p).split()
                for p in formals
            ):
                continue
            names = {p["declarator"]["name"] for p in formals}
            free = set()

            def pure_expr(x):
                k = x["kind"]
                if k == "IdentifierName":
                    value = norm(x)
                    if value not in names:
                        free.add(value)
                    return value not in adapter.function_names
                if k == "InsideExpression":
                    ranges = x["ranges"]["valueRanges"]
                    return pure_expr(x["expr"]) and all(
                        pure_expr(v)
                        and norm(v) not in names
                        and v["kind"]
                        in ("IdentifierName", "IntegerLiteralExpression", "IntegerVectorExpression")
                        for v in ranges
                        if isinstance(v, dict)
                    )
                if k == "ScopedName":
                    return norm(x) in qualified_constants
                if k in (
                    "IntegerLiteralExpression",
                    "IntegerVectorExpression",
                    "UnbasedUnsizedLiteralExpression",
                ):
                    return not XZ.search(norm(x))
                if k == "ParenthesizedExpression":
                    return pure_expr(x["expression"])
                if k == "InvocationExpression":
                    return norm(x["left"]) in adapter.pure and all(
                        p["kind"] == "OrderedArgument" and pure_expr(unwrap(p["expr"]))
                        for p in x["arguments"]["parameters"]
                        if isinstance(p, dict)
                    )
                if set(x) == {"kind", "left", "right", "operatorToken"}:
                    return (
                        x["operatorToken"]
                        in ("==", "!=", "<", "<=", ">", ">=", "&", "|", "&&", "||", "+", "-")
                        and pure_expr(x["left"])
                        and pure_expr(x["right"])
                    )
                return (
                    set(x) == {"kind", "operand", "operatorToken"}
                    and x["operatorToken"] in ("!", "~", "|", "&")
                    and pure_expr(x["operand"])
                )

            def paths(stmts):
                total = False
                for st in stmts:
                    k = st["kind"]
                    if k == "ReturnStatement" and pure_expr(st["returnValue"]):
                        total = True
                    elif k == "SequentialBlockStatement":
                        total |= paths(st.get("items", []))
                    elif (
                        k == "CaseStatement"
                        and st.get("caseKeyword") == "case"
                        and "matchesOrInside" not in st
                        and "uniqueOrPriority" not in st
                    ):
                        if not pure_expr(st["expr"]):
                            raise ValueError
                        complete = any(v["kind"] == "DefaultCaseItem" for v in st["items"])
                        for v in st["items"]:
                            if not all(
                                pure_expr(e)
                                for e in v.get("expressions", [])
                                if isinstance(e, dict)
                            ):
                                raise ValueError
                            complete &= paths([v["clause"]])
                        total |= complete
                    elif k == "ConditionalStatement":
                        cond = st["predicate"].get("conditions", [])
                        if (
                            len(cond) != 1
                            or set(cond[0]) != {"kind", "expr"}
                            or not pure_expr(cond[0]["expr"])
                        ):
                            raise ValueError
                        yes = paths([st["statement"]])
                        no = paths([st["elseClause"]["clause"]]) if "elseClause" in st else False
                        total |= yes and no
                    else:
                        raise ValueError
                return total

            try:
                if not paths(fn.get("items", [])):
                    continue
            except ValueError:
                continue
            contexts = [x for x in unit.get("members", []) if x["kind"] == "ContinuousAssign"]
            contexts.extend(
                x
                for x in nodes(unit)
                if x["kind"] in ("ConcurrentAssertionMember", "PropertyDeclaration")
            )
            calls = {
                id(x["left"])
                for member in contexts
                for x in nodes(member)
                if x["kind"] == "InvocationExpression" and norm(x["left"]) == name
            }
            if not calls:
                continue
            if any(
                x.get("identifier") == name and id(x) not in calls | {id(proto["name"])}
                for x in nodes(roots)
            ):
                continue
            adapter.function_constants[owner, name] = free
            adapter.total_functions[owner, name] = fn
            adapter.pure.add((owner, name))
    # These scalar output *variables* are stored, not IEEE floating nets. Limit
    # the exception to flat symbolic designs with no possible implicit port use.
    if (
        len(units) == 1
        and units[0]["kind"] == "ModuleDeclaration"
        and symbolic(adapter.m)
        and not any(
            x["kind"] in ("HierarchyInstantiation", "BindDirective") for x in nodes(units[0])
        )
    ):
        count = Counter(re.findall(ID, norm(units[0])))
        for p in nodes(units[0]["header"]):
            h = p.get("header", {})
            decl = p.get("declarator", {})
            if (
                p["kind"] == "ImplicitAnsiPort"
                and h.get("kind") == "VariablePortHeader"
                and h.get("direction") == "output"
                and h.get("dataType") == {"kind": "RegType", "keyword": "reg"}
                and set(decl) == {"kind", "name"}
                and count[decl["name"]] == 1
            ):
                adapter.floating.add(decl["name"])


def adapt(m: Manifest, target: str | None, out: Path, *, frozen=False) -> list[str]:
    need(not Path(out).resolve().is_relative_to(BENCHMARK), "unsafe_output", out)
    need(
        not m.unsupported_requirements,
        "upstream_requirement",
        "; ".join(m.unsupported_requirements),
    )
    need(m.input_domain == "two_state", "four_state_inputs", m.input_domain)
    need(
        target is None or all(re.fullmatch(ID, part) for part in target.split(".")),
        "target_identifier",
        target,
    )
    need(re.fullmatch(ID, m.top), "top_identifier", m.top)
    need(
        m.initialization.get("scope", m.top) == m.top,
        "startup_scope",
        m.initialization.get("scope"),
    )
    # Slang expands macros/includes and validates the original elaboration first.
    opts = ["--std", "1800-2023", "--top", m.top] + (
        ["--allow-hierarchical-const"] if m.allow_hierarchical_const else []
    )
    for k, v in m.parameters.items():
        opts += ["-G", f"{k}={v}"]
    for s in m.defines:
        opts += ["-D", s]
    for p in m.include_dirs:
        opts += ["-I", str(p)]
    tmp = out / "syntax.json"
    run(
        [
            "slang",
            *opts,
            "--cst-json",
            str(tmp),
            "--cst-json-mode",
            "simple-tokens",
            *map(str, m.files),
        ],
        out,
        "slang_elaboration",
    )
    trees = json.loads(tmp.read_text())["syntaxTrees"]
    tmp.unlink()
    adapter = Adapter(m, target.rsplit(".", 1)[-1] if target is not None else None)
    roots = [tree["root"] for tree in trees]
    need(
        not re.search(r"\bgenblk[0-9]+\b", (target or "") + " " + norm(roots)),
        "implicit_generate_path",
        "inserted proof helpers can renumber implicit generate blocks",
    )
    need(PREFIX not in norm(roots), "reserved_identifier", PREFIX)
    prepare_declarations(adapter, roots)
    diag = out / "diagnostics.json"
    check = subprocess.run(
        [
            "slang",
            *opts,
            "--diag-json",
            str(diag),
            "--error-limit",
            "0",
            "-Wunassigned-variable",
            "-Werror=undriven-net",
            "-Werror=undriven-port",
            *map(str, m.files),
        ],
        cwd=out,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if check.returncode:
        errors = [e for e in json.loads(diag.read_text()) if e["severity"] in ("fatal", "error")]
        permitted = {f"{m.top}.{v}" for v in adapter.floating}
        symbolic_paths = []
        for e in errors:
            path = e.get("symbolPath", "")
            if e.get("code") == "UndrivenPort" and path in permitted:
                continue
            name = path.rsplit(".", 1)[-1]
            need(
                m.undriven_nets == "symbolic"
                and e.get("code") == "UndrivenNet"
                and e.get("message") == f"net '{name}' is never driven"
                and path.startswith(m.top + ".")
                and all(re.fullmatch(ID, part) for part in path.split(".")),
                f"undriven_{m.undriven_nets}",
                check.stderr[-2300:],
            )
            candidates = [
                (u["header"]["name"], v)
                for u in nodes(roots)
                if u["kind"] == "ModuleDeclaration"
                for v in u.get("members", [])
                if v["kind"] == "NetDeclaration"
                and v.get("netType") in ("wire", "tri", "uwire")
                and any(x == {"kind": "Declarator", "name": name} for x in v["declarators"])
            ]
            need(len(candidates) == 1, "symbolic_net_declaration", path)
            adapter.symbols.setdefault(candidates[0][0], set()).add(name)
            symbolic_paths.append(path[len(m.top) + 1 :])
        need(errors and check.returncode == 1, "slang_diagnostics", check.stderr[-2300:])
        (out / "symbolic_nets.json").write_text(json.dumps(sorted(symbolic_paths)))
    if symbolic(m):
        # Unlike an ordinary net, a never-written static variable is storage:
        # arbitrary known bits initially, the *same* bits at every later frame.
        declarations = {}
        for unit in nodes(roots):
            if unit["kind"] != "ModuleDeclaration":
                continue
            for decl in unit.get("members", []):
                if (
                    decl["kind"] != "DataDeclaration"
                    or decl.get("modifiers")
                    or decl["type"]["kind"] not in ("RegType", "LogicType")
                ):
                    continue
                for v in decl["declarators"]:
                    if isinstance(v, dict) and set(v) == {"kind", "name"}:
                        declarations.setdefault(v["name"], []).append(unit["header"]["name"])
        paths = []
        for e in json.loads(diag.read_text()):
            path = e.get("symbolPath", "")
            name = path.rsplit(".", 1)[-1]
            candidates = declarations.get(name, [])
            if (
                e.get("code") == "UnassignedVariable"
                and e.get("message") == f"variable '{name}' is never assigned a value"
                and path.startswith(m.top + ".")
                and all(re.fullmatch(ID, seg) for seg in path.split("."))
                and len(candidates) == 1
            ):
                if frozen:
                    adapter.frozen.setdefault(candidates[0], set()).add(name)
                paths.append(path[len(m.top) + 1 :])
        if paths:
            (out / "frozen_vars.json").write_text(json.dumps(sorted(set(paths))))
    diag.unlink()
    files = []
    blockers = []
    edge_blocks = 0
    for i, tree in enumerate(trees):
        root = tree["root"]
        chunks = []
        for member in root.get("members", [root]):
            k = member["kind"]
            if k == "InterfaceDeclaration":
                allowed = {
                    "DataDeclaration",
                    "NetDeclaration",
                    "ParameterDeclarationStatement",
                    "TypedefDeclaration",
                    "ModportDeclaration",
                    "ConcurrentAssertionMember",
                    "PropertyDeclaration",
                    "ContinuousAssign",
                }
                need(
                    all(x["kind"] in allowed for x in member.get("members", []))
                    and all(x.get("direction") in (None, "input", "output") for x in nodes(member)),
                    "interface_semantics",
                    member["header"]["name"],
                )
            if k in ("ModuleDeclaration", "InterfaceDeclaration"):
                chunks.append(adapter.module(member))
            elif k == "PackageDeclaration":
                chunks.append(render_package(member, adapter))
            elif k in ("BindDirective", "TimeUnitsDeclaration"):
                chunks.append(render_clean(member))
            else:
                raise Unsupported("compilation_unit_member", k)
            automatic_locals = {
                id(x)
                for fn in nodes(member)
                if fn["kind"] == "FunctionDeclaration"
                and fn["prototype"].get("lifetime") == "automatic"
                for x in nodes(fn.get("items", []))
                if x["kind"] == "DataDeclaration"
                and "static" not in x.get("modifiers", [])
                and all(
                    "initializer" in decl for decl in x["declarators"] if isinstance(decl, dict)
                )
            }
            # Elaboration evaluates these queries on constants in their original
            # context; they do not depend on execution-frame X propagation.
            adapter.certified_queries.update(
                id(n)
                for v in nodes(member)
                if v["kind"] in ("LocalParameterDeclaration", "ParameterDeclaration")
                for n in nodes(v.get("declarators", []))
                if n["kind"] == "SystemName" and norm(n) in BIT_QUERY
            )
            automatic_locals.update(loop_indices(member, roots))
            automatic_locals.update(adapter.int_temporaries)
            # Refuse source constructs whose X/delta/process semantics synthesis loses.
            property_nodes = {
                id(x)
                for st in nodes(member)
                if st["kind"] in ("PropertyDeclaration", "ConcurrentAssertionMember")
                or st["kind"].endswith("PropertyStatement")
                for x in nodes(st)
            }
            for n in nodes(member):
                nk = n["kind"]
                bad = {
                    "CaseXStatement",
                    "CaseZStatement",
                    "AlwaysLatchBlock",
                    "SpecifyBlock",
                    "UserDefinedNetDeclaration",
                    "DefParam",
                    "FinalBlock",
                    "ClockingDriveExpression",
                    "CheckerDeclaration",
                    "ProceduralAssignStatement",
                    "ParallelBlockStatement",
                    "RandCaseStatement",
                    "DelayControl",
                    "EventTriggerStatement",
                    "WaitStatement",
                    "ForceStatement",
                    "ReleaseStatement",
                }
                need(nk not in bad or id(n) in adapter.passive_delays, "source_semantics", nk)
                if nk == "AttributeInstance":
                    attr_item = r'(?:async|async_reg\s*=\s*"true"|dont_touch\s*=\s*"true"|no_ungroup|no_boundary_optimization|shreg_extract\s*=\s*"no"|ram_style\s*=\s*"[^"]+"|ramstyle\s*=\s*"[^"]+")'
                    need(
                        re.fullmatch(rf"\( *\* *{attr_item}(?: *, *{attr_item})* *\* *\)", norm(n)),
                        "attribute",
                        norm(n),
                    )
                if nk in ("DataDeclaration", "VariablePortHeader") and symbolic(m):
                    dt = n.get("type", n.get("dataType", {}))
                    is_auto = any(
                        mod_tok == "automatic"
                        for mod_tok in (n.get("modifiers") or [])
                        if isinstance(mod_tok, str)
                    )
                    if not is_auto and id(n) not in automatic_locals:
                        need(
                            dt.get("kind")
                            not in ("ByteType", "ShortIntType", "IntType", "LongIntType"),
                            "two_state_storage",
                            norm(n)[:120],
                        )
                if (
                    nk in ("AlwaysBlock", "AlwaysFFBlock")
                    and n["statement"]["kind"] == "TimingControlStatement"
                ):
                    edge_blocks += 1
                    loop_step_nodes = {
                        id(x)
                        for fl in nodes(n["statement"])
                        if fl["kind"] == "ForLoopStatement"
                        for x in nodes(fl.get("steps", []))
                    }
                    for a in nodes(n["statement"]):
                        if id(a) in loop_step_nodes:
                            continue
                        if a["kind"] == "AssignmentExpression":
                            blockers.append((member["header"]["name"], norm(a["left"]), id(n)))
                        elif (
                            (
                                a["kind"].endswith("AssignmentExpression")
                                and a["kind"] != "NonblockingAssignmentExpression"
                            )
                            or "increment" in a["kind"].lower()
                            or "decrement" in a["kind"].lower()
                        ):
                            raise Unsupported("clocked_side_effect", norm(a))
                if nk == "CaseStatement":
                    need(
                        (n.get("caseKeyword") == "case" and "matchesOrInside" not in n)
                        or id(n) in adapter.certified_cases,
                        "case_semantics",
                        norm(n)[:160],
                    )
                if (
                    nk == "SystemName"
                    and norm(n) not in QUERY
                    and id(n) not in adapter.certified_queries
                    and not (norm(n) in BIT_QUERY and id(n) in property_nodes)
                ):
                    # Functions in removed assertion diagnostics / unselected properties have no RTL effect.
                    need(
                        not re.search(re.escape(norm(n)) + r"\b", chunks[-1]),
                        "system_function",
                        norm(n),
                    )
            need(
                not XZ.search(chunks[-1]),
                "four_state_literal",
                member.get("header", {}).get("name", k),
            )
        f = f"unit_{i}.sv"
        (out / f).write_text("\n".join(chunks).replace("__vigil_default_X", "'x"))
        files.append(f)
    sequences = {n["name"] for n in nodes(roots) if n["kind"] == "SequenceDeclaration"}
    if sequences:
        emitted = set(re.findall(ID, " ".join((out / f).read_text() for f in files)))
        need(not sequences & emitted, "sequence_reference", sorted(sequences & emitted))
    need(adapter.found, "unresolved_target", target)
    # Do not let synthesis fold an IEEE floating net to a don't-care, or
    # replace a Vigil symbolic domain input with an unclocked anyseq.
    pre = run(["slang", "-E", "--directives", *opts, *map(str, m.files)], out, "preprocessor")
    special = re.search(
        r"`(?:unconnected_drive|pragma|protect|begin_keywords|default_decay_time|default_trireg_strength)\b|`default_nettype\s+(?!wire\b|none\b)\w+",
        pre,
    )
    need(not special, "compiler_directive", special[0] if special else "")
    # Blocking inter-process dependencies may require Vigil's nondeterministic scheduler.
    if edge_blocks > 1 or any(module != m.top for module, _, _ in blockers):
        module_types = {
            u["header"]["name"] for u in nodes(roots) if u["kind"] == "ModuleDeclaration"
        }
        instance_names = {x.get("name") for x in nodes(roots) if x["kind"] == "InstanceName"}
        for module, signal, owner in sorted(set(blockers)):
            need(re.fullmatch(ID, signal), "blocking_race", f"{module}.{signal}")
            units = [
                m
                for m in nodes(roots)
                if m["kind"] == "ModuleDeclaration" and m["header"]["name"] == module
            ]
            need(len(units) == 1, "blocking_race", module)
            unit = units[0]
            proc = next(x for x in nodes(unit) if id(x) == owner)
            body = proc["statement"]["statement"]
            if (
                body["kind"] == "SequentialBlockStatement"
                and any(
                    x["kind"] == "DataDeclaration"
                    and x.get("declarators") == [{"kind": "Declarator", "name": signal}]
                    for x in body.get("items", [])
                )
                and signal not in adapter.external_names
                and not any(
                    x["kind"] in ("TaskDeclaration", "FunctionDeclaration") for x in nodes(body)
                )
                and not any(
                    signal in re.findall(ID, norm(x)) for x in unit["members"] if x is not proc
                )
            ):
                # A procedural-block local cannot connect to a module port or
                # wildcard bind. A named block may be observed hierarchically.
                continue
            wildcard_process = norm(proc["statement"]["timingControl"]) in (
                "@ *",
                "@ ( * )",
            )
            reason = "uncertified_comb_settling" if wildcard_process else "blocking_race"
            if module != m.top:
                # Only a direct private variable qualifies. A port, a bind,
                # wildcard connection or a hierarchical read can escape it.
                private = [
                    x
                    for x in unit.get("members", [])
                    if x["kind"] == "DataDeclaration"
                    and any(
                        isinstance(v, dict) and v.get("name") == signal for v in x["declarators"]
                    )
                ]
                need(
                    len(private) == 1
                    and signal not in re.findall(ID, norm(unit["header"]))
                    and not any(
                        x["kind"] == "BindDirective"
                        and (
                            x["target"]["kind"] != "IdentifierName"
                            or x["target"]["identifier"] not in module_types
                            or x["target"]["identifier"] == module
                            or x["target"]["identifier"] in instance_names
                            or set(x) != {"kind", "bind", "target", "instantiation"}
                        )
                        or x.get("separator") == "."
                        and signal in re.findall(ID, norm(x["right"]))
                        for x in nodes(roots)
                    ),
                    reason,
                    f"{module}.{signal}",
                )
                need(
                    not any(
                        x["kind"] in ("WildcardPortConnection", "HierarchyInstantiation")
                        for x in nodes(unit)
                    ),
                    reason,
                    f"{module}.{signal}",
                )
                for item in unit["members"]:
                    if id(item) != owner and item is not private[0]:
                        need(
                            signal not in re.findall(ID, norm(item)),
                            reason,
                            f"{module}.{signal}",
                        )
            for block in nodes(unit if module != m.top else roots):
                if (
                    block["kind"]
                    in (
                        "AlwaysBlock",
                        "AlwaysFFBlock",
                        "AlwaysCombBlock",
                        "ContinuousAssign",
                        "FunctionDeclaration",
                        "HierarchyInstantiation",
                        "EqualsValueClause",
                    )
                    and id(block) != owner
                    and any(a.get("identifier") == signal for a in nodes(block))
                ):
                    raise Unsupported(reason, signal)
    (out / "temporal.sv").write_text("\n".join(adapter.helpers.values()))
    return files


def contracts(
    m: Manifest,
    ports: dict[str, int],
    events: set[str],
    samples: set[str],
    out: Path,
    net_ports=(),
    *,
    optimize_shadows=True,
) -> dict[str, str]:
    """Generate constraints at settled boundaries, with holds on the intervening active tick."""
    need(not out.resolve().is_relative_to(BENCHMARK), "unsafe_output", out)
    clocks = {c["signal"]: c for c in m.clocks}
    resets = {r["signal"]: r["active_level"] for r in m.resets}
    locked = resets if m.reset_mode == "locked" else {}
    need(
        all(
            re.fullmatch(ID, n)
            and n not in {"settled", "stage", "valid", "entered", "running"}
            and (not n.startswith(PREFIX) or n in net_ports)
            for n in ports
        ),
        "port_identifier",
        list(ports),
    )
    for n in clocks.keys() | resets.keys():
        need(ports.get(n) == 1, "scalar_port", n)
    owners = {}
    rates = {}
    roots = {}
    for n, c in clocks.items():
        root = n
        while "interval" in clocks[root]:
            root = clocks[root]["interval"]["reference"]
        roots[n] = root
        for p in c["inputs"]:
            need(p in ports, "clock_input", p)
            owners.setdefault(p, set()).add(n)
        for p in c["rate_inputs"]:
            need(p in ports and p not in events, "rate_input", p)
            rates[p] = n
    progress = {roots[n] for n, c in clocks.items() if c["progress"]}
    if len(set(roots.values())) == 1:
        progress.update(roots.values())
    need(
        all(s in roots and roots[s] in progress for s in samples),
        "unproved_sampling_progress",
        str(samples),
    )
    events = events | set(rates.values())
    asyncs = events - set(clocks) - set(locked)
    predicates = {}
    for i, step in enumerate(m.initialization.get("steps", [])):
        expr = atom(step["assume"])
        if re.fullmatch(r"[A-Za-z_0-9!&|=()\s]+", expr) and all(
            ports.get(x) == 1 for x in re.findall(ID, expr)
        ):
            continue
        # Evaluate in the real design scope, not in an unsigned contract port
        # or via textual parameter substitution (which can change the width).
        for term in expr.split("&&"):
            single = re.fullmatch(rf"\s*!?\s*({ID})\s*", term)
            if single and ports.get(single[1]) == 1:
                continue
            match = re.fullmatch(rf"\s*({ID})\s*(?:==|!=|<=|>=|<|>)\s*({ID}|[0-9]+)\s*", term)
            need(
                match
                and match[1] in ports
                and (
                    match[2].isdigit()
                    or re.fullmatch(
                        r"(?:[0-9]+|[0-9]+'[hH][0-9a-fA-F_]+)", str(m.parameters.get(match[2], ""))
                    )
                ),
                "startup_predicate",
                term,
            )
        predicates[f"{PREFIX}startup{i}"] = expr
    args = ", ".join(
        [*(f"input [{w-1}:0] {p}" for p, w in ports.items()), *(f"input {p}" for p in predicates)]
    )
    cs = [
        f"module __vigil_contract({args});",
        timer(m),
        "reg valid=0; always @($global_clock) valid<=1;",
    ]

    def assume(when, expr):
        return f"always @* if({when}) assume({expr});"

    old = {p: f"__vigil_old_{p}" for p in ports}
    shadow_init = "=0" if optimize_shadows else ""
    for p, w in ports.items():
        cs += [
            f"reg [{w-1}:0] {old[p]}{shadow_init}; always @($global_clock) {old[p]}<={p};",
            assume("!settled" if p in rates else "settled && valid", f"{p}=={old[p]}"),
        ]

    def advanced(n):
        return PREFIX + "adv_" + n

    def phase(n):
        return PREFIX + "phase_" + n

    def edge(n, kind):
        return f"({advanced(n)} && " + (
            f"{phase(n)}==1)" if kind == "posedge" else f"{phase(n)}[0])"
        )

    for n, c in clocks.items():
        ph, adv = phase(n), advanced(n)
        ini = f"={c['initial_phase']}" if "initial_phase" in c else ""
        cs += [
            f"reg [1:0] {ph}{ini}; (* anyseq *) reg {adv};",
            f"always @($global_clock) if(settled && running && {adv}) {ph}<={ph}+1;",
            assume("settled && running", f"{n}=={ph}[1]"),
        ]
        # On an infinite single-clock trace the finite prefix ends, settled
        # recurs, and the mandatory advance disjunction below is a singleton.
        if n in progress and len(clocks) > 1:
            cs += [f"always @* assume property(s_eventually(settled && running && {adv}));"]
    cs.append(assume("settled && running", " || ".join(map(advanced, clocks))))
    for n, c in clocks.items():
        if "interval" not in c:
            continue
        i = c["interval"]
        w = i["max_edges"].bit_length()
        ini = f"={i['initial_gap']}" if "initial_gap" in i else ""
        g = PREFIX + "gap_" + n
        e = g + "_effective"
        child = edge(n, i["child_edges"])
        ref = edge(i["reference"], i["reference_edges"])
        cs += [
            f"reg [{w-1}:0] {g}{ini}; wire [{w}:0] {e}={{1'b0,{g}}}+{ref};",
            assume(
                "settled && running",
                f'{e}<={i["max_edges"]} && (!{child} || {e}>={i["min_edges"]})',
            ),
            f"always @($global_clock) if(settled && running) {g}<={child}?0:{e};",
        ]
    async_changed = " || ".join(f"({a}!={old[a]})" for a in sorted(asyncs)) or "1'b0"

    def hold_input(p, when):
        # A rate FF still reads its old value at the active tick; constrain
        # its commit at the *following* settled boundary (including startup).
        if p not in rates:
            return assume(when, f"{p}=={old[p]}")
        check = f"{PREFIX}commit_{len(cs)}_{len(commit_checks)}"
        commit_checks.append(check)
        return f"reg {check}=0; always @($global_clock) {check}<=({when}); " + assume(
            f"settled && {check}", f"{p}=={old[p]}"
        )

    # At t=0 settled=1 and valid=0: neither the active hold nor the
    # settled equality observes a shadow until after its first write.
    commit_checks = []
    shared_holds = {}
    for p in sorted(ports.keys() - clocks.keys()):
        if p in locked:
            cs.append(assume("settled && running", f"{p}=={1-locked[p]}"))
            continue
        holds = []
        if p in rates:
            n = rates[p]
            holds = ["!" + edge(n, clocks[n]["rate_edges"])]
        else:
            for n in sorted(owners.get(p, clocks)):
                c = clocks[n]
                holds.append(
                    f'!({advanced(n)} && {phase(n)}=={c["change_phase"]})'
                    if p not in asyncs and "change_phase" in c
                    else edge(n, "both_edges")
                )
        expr = " || ".join(holds)
        if not optimize_shadows or expr not in shared_holds:
            shared_holds[expr] = PREFIX + "hold_" + p
            hold = shared_holds[expr]
            cs.append(f"reg {hold}{shadow_init}; always @($global_clock) {hold}<=({expr});")
        hold = shared_holds[expr]
        cs += [
            hold_input(
                p,
                "!settled && running && ("
                + hold
                + (" || " + async_changed if p not in asyncs and p not in rates else "")
                + ")",
            ),
        ]
    init = ["reg entered=0; always @($global_clock) if(settled && running) entered<=1;"]
    cfg = m.initialization
    steps = cfg.get("steps", [])
    if cfg["kind"] == "reset":
        p = cfg["signal"]
        need(p in events, "reset_not_event", p)
        a = cfg["active_level"]
        steps = [
            {"assume": f"{p}=={v}", "hold": sorted(ports.keys() - {p}) if j else []}
            for j, v in enumerate((1 - a, a, 1 - a))
        ]
    if cfg["kind"] == "sequence":
        changed = " || ".join(f"({a}!={old[a]})" for a in sorted(events)) or "1'b0"
        for p in sorted(ports.keys() - events):
            init.append(hold_input(p, f"!settled && !running && ({changed})"))
    for j, s in enumerate(steps):
        pred = atom(s["assume"])
        if f"{PREFIX}startup{j}" in predicates:
            pred = f"{PREFIX}startup{j}"
        need(re.fullmatch(r"[A-Za-z_0-9!&|=()\s]+", pred), "startup_boolean_predicate", pred)
        need(
            pred in predicates or all(ports.get(x) == 1 for x in re.findall(ID, pred)),
            "startup_predicate",
            pred,
        )
        init.append(assume(f"settled && !entered && stage=={j}", pred))
        for p in s["hold"]:
            need(p in ports, "startup_hold", p)
            init.append(hold_input(p, f"!settled && stage=={j-1}"))
    (out / "init_contract.sv").write_text("\n".join(init) + "\n")
    (out / "clock_contract.sv").write_text(
        "\n".join(cs) + '\n`include "init_contract.sv"\nendmodule\n'
    )
    return predicates
