"""Translate BTOR2 to a word-level VMT transition system for nuXmv."""

from pathlib import Path
import re


class UnsupportedBtor2Error(ValueError):
    pass


def require(ok, message="operand/result sort mismatch"):
    if not ok:
        raise UnsupportedBtor2Error(message)


def number(s):
    require(re.fullmatch(r"-?(0|[1-9][0-9]*)", s), f"invalid integer: {s}")
    return int(s)


def typ(s):
    if isinstance(s, tuple):
        return f"(Array {typ(s[0])} {typ(s[1])})"
    return f"(_ BitVec {s})"


def bv(i, w):
    value = i if i >= 0 else (1 << w) + i
    if value.bit_length() <= 1024:
        return f"(_ bv{value} {w})"
    # Binary/hex formatting has no Python decimal-digit limit.
    return f"#x{value:0{w // 4}x}" if w % 4 == 0 else f"#b{value:0{w}b}"


def call(op, *args):
    return "(" + " ".join((op, *args)) + ")"


def junction(op, terms):
    if not terms:
        return "true" if op == "and" else "false"
    return terms[0] if len(terms) == 1 else call(op, *terms)


def boolean(a):
    return call("=", a, "#b1")


def bit(a):
    return call("ite", a, "#b1", "#b0")


CONSTANT = set("ones one zero const constd consth".split())
UNARY = set("not neg inc dec redand redor redxor slice uext sext".split())
BINARY = set(
    "iff implies eq neq sgt ugt sgte ugte slt ult slte ulte and nand nor or xnor xor rol ror sll sra srl add mul sdiv udiv smod srem urem sub saddo uaddo sdivo smulo umulo ssubo usubo concat read".split()
)
TERNARY = {"write", "ite"}


def expression(op, s, sorts, args, params):
    if op in CONSTANT:
        require(isinstance(s, int))
        if op in {"zero", "one", "ones"}:
            return bv({"zero": 0, "one": 1, "ones": -1}[op], s)
        (text,) = params
        pattern, base = {
            "const": ("[01]+", 2),
            "constd": ("-?[0-9]+", 10),
            "consth": ("[0-9a-fA-F]+", 16),
        }[op]
        require(re.fullmatch(pattern, text), "invalid constant")
        if base == 10 and len(text) > 640:
            value = 0
            for block in re.findall(r"[0-9]{1,9}", text):
                value = value * 10 ** len(block) + int(block)
            if text.startswith("-"):
                value = -value
        else:
            value = int(text, base)
        require(op != "const" or len(text) == s, "wrong binary constant width")
        require(-(1 << (s - 1)) <= value < 1 << s, "constant out of range")
        return bv(value, s)
    a, *rest = args
    w = sorts[0]
    if op == "ite":
        require(sorts == [1, s, s])
        return call("ite", boolean(a), *rest)
    if op in {"read", "write"}:
        require(isinstance(w, tuple) and sorts[1] == w[0])
        require(s == w[1] if op == "read" else s == w and sorts[2] == w[1])
        return call("select" if op == "read" else "store", *args)
    if op in {"eq", "neq"}:
        require(s == 1 and w == sorts[1])
        return bit(call("=" if op == "eq" else "distinct", *args))
    require(all(isinstance(x, int) for x in [s, *sorts]))
    if op in {"uext", "sext"}:
        n = number(params[0])
        require(n >= 0 and s == w + n)
        ext = "sign" if op == "sext" else "zero"
        return call(f"(_ {ext}_extend {n})", a) if n else a
    if op == "slice":
        hi, lo = map(number, params)
        require(0 <= lo <= hi < w and s == hi - lo + 1)
        return call(f"(_ extract {hi} {lo})", a)
    if op == "concat":
        require(s == sum(sorts))
        return call(op, *args)
    if op.startswith("red"):
        require(s == 1)
        if op == "redand":
            return bit(call("=", a, bv(-1, w)))
        if op == "redor":
            return bit(call("distinct", a, bv(0, w)))
        # Fold parity with logarithmically many word shifts/XORs.
        bindings = []
        for k in range((w - 1).bit_length()):
            x = f"par{k}"
            bindings.append(f"(let (({x} (bvxor {a} (bvlshr {a} {bv(1 << k, w)})))) ")
            a = x
        return "".join(bindings) + call("(_ extract 0 0)", a) + ")" * len(bindings)
    require(all(x == w for x in sorts))
    if op in {"iff", "implies"}:
        require(s == w == 1)
        return bit(call("=" if op == "iff" else "=>", *map(boolean, args)))
    if op in "sgt ugt sgte ugte slt ult slte ulte".split():
        require(s == 1)
        return bit(call("bv" + op.replace("te", "e"), *args))
    if op.endswith("o"):
        require(s == 1)
        if op == "sdivo":
            return bit(
                call("and", call("=", a, bv(1 << (w - 1), w)), call("=", rest[0], bv(-1, w)))
            )
        ext = f'(_ {"sign" if op[0] == "s" else "zero"}_extend {w})'
        result = call("bv" + op[1:-1], *(call(ext, t) for t in args))
        truncated = call(f"(_ extract {w-1} 0)", "wide")
        overflow = call("distinct", "wide", call(ext, truncated))
        return f"(let ((wide {result})) {bit(overflow)})"
    require(s == w)
    if op in {"udiv", "sdiv", "urem", "srem", "smod"}:
        # nuXmv rejects word division by literal zero even in a dead branch.
        zero = call("=", rest[0], bv(0, w))
        divisor = call("ite", zero, bv(1, w), rest[0])
        fallback = a
        if op == "udiv":
            fallback = bv(-1, w)
        elif op == "sdiv":
            fallback = call("ite", call("bvslt", a, bv(0, w)), bv(1, w), bv(-1, w))
        return call("ite", zero, fallback, call("bv" + op, a, divisor))
    if op in {"rol", "ror"}:
        distance = call("bvurem", rest[0], bv(w, w))
        left, right = ("bvshl", "bvlshr") if op == "rol" else ("bvlshr", "bvshl")
        return call(
            "bvor", call(left, a, distance), call(right, a, call("bvsub", bv(w, w), distance))
        )
    if op in {"nand", "nor", "xnor"}:
        return call("bvnot", call("bv" + {"nand": "and", "nor": "or", "xnor": "xor"}[op], *args))
    if op in {"inc", "dec"}:
        return call("bvadd" if op == "inc" else "bvsub", a, bv(1, w))
    return call("bv" + {"sll": "shl", "sra": "ashr", "srl": "lshr"}.get(op, op), *args)


class Model:
    def __init__(self):
        self.sorts, self.nodes, self.expr, self.deps = {}, {}, {}, {}
        self.input_dependent, self.states, self.constants = set(), set(), set()
        self.state_deps = {}
        self.roots = []
        self.state_rhs = {}
        self.ports, self.bound = {}, set()
        self.lines, self.init, self.trans, self.constraints = [], [], [], []
        self.bad, self.groups, self.fair = [], [], []
        self.last = 0

    def define(self, name, sort, value):
        self.lines.append(f"(define-fun {name} () {sort} {value})")

    def state(self, name, sort):
        for var in (name, name + "_next"):
            self.lines.append(f"(declare-fun {var} () {sort})")
        self.define(name + "_pair", sort, f"(! {name} :next {name}_next)")
        return name

    def ref(self, i, prime=False):
        require(abs(i) in self.nodes, f"undefined node {i}")
        name = f"n{abs(i)}" + ("_next" if prime else "")
        if i < 0:
            require(isinstance(self.nodes[-i], int), "negated array")
            return call("bvnot", name)
        return name

    def pred(self, i, prime=False):
        require(self.nodes[abs(i)] == 1, "expected a one-bit predicate")
        return boolean(self.ref(i, prime))

    def parse(self, words):
        idstr, op, *fields = words
        i = number(idstr)
        require(i > self.last, "non-increasing node id")
        self.last = i

        def take(n):
            require(len(fields) in (n, n + 1), f"wrong arity for {op}")
            return fields[:n], fields[n:]

        if op == "sort":
            kind = fields.pop(0)
            if kind == "bitvec":
                args, _ = take(1)
                w = number(args[0])
                require(w > 0, "zero width")
                self.sorts[i] = w
            else:
                require(kind == "array", f"unknown sort {kind}")
                args, _ = take(2)
                sorts = tuple(self.sorts[number(a)] for a in args)
                require(all(isinstance(s, int) for s in sorts), "nested array not supported")
                self.sorts[i] = sorts
            return
        if op in {"output", "fair", "justice", "bad", "constraint"}:
            n = number(fields.pop(0)) if op == "justice" else 1
            require(n > 0, "empty or negative justice arity")
            args, symbol = take(n)
            ids = list(map(number, args))
            for j in ids:
                self.ref(j)
            if op == "output":
                require(isinstance(self.nodes[abs(ids[0])], int))
                if symbol:
                    self.ports.setdefault(symbol[0], set()).add(ids[0])
            else:
                self.roots.extend(map(abs, ids))
                terms = [self.pred(j) for j in ids]
                if op == "justice":
                    self.groups.append(terms)
                elif op == "constraint":
                    self.constraints.extend(ids)
                else:
                    (self.bad if op == "bad" else self.fair).extend(terms)
            return
        s = self.sorts[number(fields.pop(0))]
        if op in {"input", "state"}:
            _, symbol = take(0)
            self.nodes[i] = s
            (self.states if op == "state" else self.input_dependent).add(i)
            if op == "state":
                self.state_deps[i] = {i}
            self.state(f"n{i}", typ(s))  # input = state with unrestricted successor
            if symbol:
                self.ports.setdefault(symbol[0], set()).add(i)
            return
        if op in {"init", "next"}:
            args, _ = take(2)
            j, k = map(number, args)
            val = self.ref(k)
            require(j in self.states and self.nodes[j] == s, "expected state of declared sort")
            require((op, j) not in self.bound, f"duplicate {op} for {j}")
            self.bound.add((op, j))
            self.state_rhs.setdefault(j, []).append(abs(k))
            if op == "init":
                k_states = self.state_deps.get(abs(k), set())
                require(
                    abs(k) not in self.input_dependent and all(st < j for st in k_states),
                    "invalid initializer dependency",
                )
            if op == "init" and isinstance(s, tuple) and self.nodes[abs(k)] == s[1]:
                require(abs(k) in self.constants, "array fill requires a constant")
                val = call(f"(as const {typ(s)})", val)
            else:
                require(self.nodes[abs(k)] == s)
            (self.init if op == "init" else self.trans).append(
                call("=", self.ref(j, op == "next"), val)
            )
            return
        require(op in CONSTANT | UNARY | BINARY | TERNARY, f"unknown opcode {op}")
        n = 1 if op in UNARY else 2 if op in BINARY else 3 if op in TERNARY else 0
        p = 2 if op == "slice" else int(op in {"const", "constd", "consth", "sext", "uext"})
        args, _ = take(n + p)
        refs = [number(v) for v in args[:n]]
        value = expression(
            op, s, [self.nodes[abs(j)] for j in refs], [self.ref(j) for j in refs], args[n:]
        )
        self.nodes[i], self.expr[i], self.deps[i] = s, value, list(map(abs, refs))
        if any(j in self.input_dependent for j in self.deps[i]):
            self.input_dependent.add(i)
        sdeps = set()
        for dep in self.deps[i]:
            sdeps.update(self.state_deps.get(dep, ()))
        if sdeps:
            self.state_deps[i] = sdeps
        if op in CONSTANT:
            self.constants.add(i)
        self.define(f"n{i}", typ(s), value)

    def restrict(self):
        # Prime only the expression DAG reachable from assumptions.
        needed = set(map(abs, self.constraints))
        for i in reversed(self.deps):
            if i in needed:
                needed.update(self.deps[i])
        for i, expr in self.expr.items():
            if i in needed:
                self.define(
                    f"n{i}_next", typ(self.nodes[i]), re.sub(r"\bn\d+\b", r"\g<0>_next", expr)
                )
        for i in self.constraints:
            self.init.append(self.pred(i))
            self.trans.extend([self.pred(i), self.pred(i, True)])

    def port(self, name):
        ids = self.ports.get(name, set())
        require(len(ids) == 1, f"missing or ambiguous port: {name}")
        return self.pred(next(iter(ids)))

    def liveness(self, live, fair, compact):
        # On an accepting run suffix rises exactly once. Prune guesses on
        # which A ever occurs (the reference automaton spoils them forever).
        # Never guessing still extends *every* DUT path, including bad paths.
        def unconditional(name):
            self.port(name)  # check uniqueness and width
            (i,) = self.ports[name]
            return self.expr.get(abs(i)) == bv(int(i > 0), 1)

        if (
            compact
            and len(live) == 1
            and not self.groups
            and len(self.fair) + len(fair) <= 1
            and all(unconditional(en) for en, _ in fair)
        ):
            self.fair.extend(self.port(a) for _, a in fair)
            en, a = map(self.port, live[0])
            q = self.state("suffix", "Bool")
            self.init.append(call("not", q))
            self.trans.extend(
                [
                    call("=>", q, "suffix_next"),
                    call("=>", "suffix_next", call("or", q, en)),
                    call("=>", "suffix_next", call("not", a)),
                ]
            )
            self.groups.append([q])
            accept = junction("and", [q, *self.fair])
            self.define("property_live", "Bool", f"(! (not {accept}) :live-property 0)")
            return 1
        for idx, (en, a) in enumerate(fair):
            pending = self.state(f"pending{idx}", "Bool")
            self.init.append(call("not", pending))
            self.trans.append(
                call(
                    "=",
                    pending + "_next",
                    call("and", call("or", pending, self.port(en)), call("not", self.port(a))),
                )
            )
            self.fair.append(call("not", pending))
        for idx, (en, a) in enumerate(live):
            # Guess an enabled request. A on the guess step or any later
            # step permanently spoils it, without introducing a deadlock.
            q = self.state(f"committed{idx}", "Bool")
            spoiled = self.state(f"spoiled{idx}", "Bool")
            self.init.extend([call("not", q), call("not", spoiled)])
            self.trans.extend(
                [
                    call("=>", q, q + "_next"),
                    call("=>", q + "_next", call("or", q, self.port(en))),
                    call(
                        "=",
                        spoiled + "_next",
                        call("or", spoiled, call("and", q + "_next", self.port(a))),
                    ),
                ]
            )
            self.groups.append([call("and", q, call("not", spoiled))])
        require(self.groups, "no liveness obligation")
        conditions = self.groups[0].copy()
        if len(self.groups) > 1:
            # Choose *one* violated justice property for the whole trace.
            w = (len(self.groups) - 1).bit_length()
            q = self.state("justice_choice", typ(w))
            self.trans.append(call("=", q + "_next", q))
            conditions = [
                junction(
                    "or",
                    [
                        call("and", call("=", q, bv(i, w)), g[j] if j < len(g) else "true")
                        for i, g in enumerate(self.groups)
                    ],
                )
                for j in range(max(map(len, self.groups)))
            ]
        conditions.extend(self.fair)
        m = len(conditions)
        accept = conditions[0]
        if m > 1:
            w = m.bit_length()
            q = self.state("buchi_phase", typ(w))
            self.init.append(call("=", q, bv(0, w)))
            hits = [call("and", call("=", q, bv(i, w)), b) for i, b in enumerate(conditions)]
            succ = q
            for i in reversed(range(m)):
                succ = call("ite", hits[i], bv((i + 1) % m, w), succ)
            self.trans.append(call("=", q + "_next", succ))
            accept = hits[-1]
        self.define("property_live", "Bool", f"(! (not {accept}) :live-property 0)")
        return m


def convert_btor2_to_vmt(
    btor2_path: Path,
    vmt_path: Path,
    live_specs: list[tuple[str, str]] | None = None,
    fair_specs: list[tuple[str, str]] | None = None,
    *,
    optimize=True,
    sliced_path: Path | None = None,
) -> dict:
    """Write one co-Büchi property checking *all* selected obligations.

    Each native justice line is a separate counterexample acceptance set
    (conjunction of GF predicates). Native fair predicates apply to all sets.
    Yosys port pairs are (EN, A) of the lowered cell, not raw SV expressions.
    """
    model = Model()
    rows = []
    with Path(btor2_path).open() as source:
        for lineno, line in enumerate(source, 1):
            # A semicolon *inside* a symbol is part of the name.
            words = re.split(r"(?<!\S);", line, maxsplit=1)[0].split()
            if words:
                try:
                    model.parse(words)
                    rows.append(words)
                except (IndexError, KeyError, ValueError) as exc:
                    raise UnsupportedBtor2Error(f"{btor2_path}:{lineno}: {exc}") from exc
    if optimize:
        # Validate even the discarded equations above. Init dependencies are
        # acyclic, and next RHSs total: a projected run always has an extension.
        roots = model.roots.copy()
        for en, a in [*(live_specs or []), *(fair_specs or [])]:
            for name in (en, a):
                model.port(name)  # validate against the *unsliced* namespace
                roots.extend(map(abs, model.ports[name]))
        seen = set()
        while roots:
            i = roots.pop()
            if i not in seen:
                seen.add(i)
                roots.extend(model.deps.get(i, ()))
                roots.extend(model.state_rhs.get(i, ()))

        def retained(row):
            i, op, *fields = row
            if op in ("next", "init"):
                return int(fields[1]) in seen
            if op == "output":
                return abs(int(fields[0])) in seen
            return int(i) not in model.nodes or int(i) in seen

        rows = [r for r in rows if retained(r)]
        model = Model()
        for row in rows:
            model.parse(row)
        if sliced_path is not None:
            Path(sliced_path).write_text("".join(" ".join(row) + "\n" for row in rows))
    model.restrict()
    m = model.liveness(live_specs or [], fair_specs or [], optimize)
    for i, bad in enumerate(model.bad, 1):
        model.define(f"property_bad{i}", "Bool", f"(! (not {bad}) :invar-property {i})")
    for tag in ("init", "trans"):
        model.define(
            "model_" + tag, "Bool", f'(! {junction("and", getattr(model, tag))} :{tag} true)'
        )
    Path(vmt_path).write_text("\n".join(model.lines) + "\n")
    return {
        "states": len(model.states),
        "bad_properties": len(model.bad),
        "live_obligations": len(model.groups),
        "fairness_conditions": len(model.fair),
        "buchi_conditions": m,
    }
