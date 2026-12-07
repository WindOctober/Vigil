"""Convert one manifest assertion to one backend, publishing only validated output."""

from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from .manifest import BENCHMARK, Manifest, ManifestError, load_manifest
from .sv_adapter import PREFIX, Unsupported, adapt, contracts, need, run, symbolic


@dataclass(frozen=True)
class ConversionResult:
    status: str
    reason: str = ""
    detail: str = ""


def yosys(path: Path, script: str, content: str) -> None:
    (path / script).write_text(content.strip() + "\n")
    run(
        [os.environ.get("YOSYS_BIN", "yosys"), "-Q", "-T", "-s", script],
        path,
        "yosys_" + script.split(".")[0],
    )


def dump(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n")


def known_bit_check(top, d, discard):
    """One combinational induction step: known ports and storage must give known
    monitor operands and next storage. In particular proc's unreachable X mux
    arms need not be guessed away with setundef. This is not a trace assumption.
    """
    from copy import deepcopy

    top = deepcopy(top)
    q = top["ports"]
    observations = []
    exhaustive = []
    divisors = {}
    for p in list(q):
        if q[p]["direction"] == "output":
            observations.extend(q.pop(p)["bits"])
    for name, c in list(top["cells"].items()):
        k = c["type"]
        v = c["connections"]
        if k in ("$div", "$mod"):
            denominator = tuple(v["B"])
            observations.extend(denominator)
            if "1" not in denominator and denominator not in divisors:
                port = PREFIX + f"denominator{len(divisors)}"
                divisors[denominator] = port
                q[port] = {"bits": list(denominator), "direction": "output"}
                top["netnames"][port] = {
                    "bits": list(denominator),
                    "hide_name": 0,
                    "attributes": {},
                }
        if k in ("$eqx", "$nex"):
            observations.extend(v["A"] + v["B"])
        if k == PREFIX + "exhaustive":
            exhaustive.extend(v["v"])
        if k != "$dff" and not k.startswith(PREFIX):
            continue
        if name not in discard:
            for field, bits in v.items():
                if c["port_directions"][field] == "input":
                    observations.extend(bits)
                else:
                    p = f"{PREFIX}cut{len(q)}"
                    q[p] = {"bits": bits, "direction": "input"}
                    top["netnames"][p] = {"bits": bits, "hide_name": 0, "attributes": {}}
        del top["cells"][name]
    p = PREFIX + "probe"
    q[p] = {"bits": observations, "direction": "output"}
    top["netnames"][p] = {"bits": observations, "hide_name": 0, "attributes": {}}
    # Memories inferred from complete/partial case tables retain word shape in
    # the published model; only the private combinational check maps them.
    memories = {m.lstrip("\\") for m in top.get("memories", {})}
    for c in top["cells"].values():
        if c["type"].startswith("$mem"):
            mem = c["parameters"].get("MEMID", "").lstrip("\\")
            need(mem in memories and mem.startswith("$auto$proc_rom."), "memory_semantics", mem)
    # Declared images with *no* read, write or init port are unobservable.
    if exhaustive:
        top["ports"][PREFIX + "table_ok"] = {"bits": exhaustive, "direction": "output"}
        top["netnames"][PREFIX + "table_ok"] = {
            "bits": exhaustive,
            "hide_name": 0,
            "attributes": {},
        }
    path = d / "model/known.json"
    dump(path, {"modules": {"probe": top}})
    script = f"read_json model/known.json; memory_map; opt -noff -keepdc; sat -set-def-inputs -set-any-undef {p}"
    for port in divisors.values():
        report = run(
            [
                os.environ.get("YOSYS_BIN", "yosys"),
                "-Q",
                "-T",
                "-p",
                script.split("; sat")[0] + f"; sat -set-def-inputs -set {port} 0",
            ],
            d,
            "divisor_check",
        )
        need("SAT solving finished - no model found" in report, "possible_zero_divisor", port)
    report = run(
        [os.environ.get("YOSYS_BIN", "yosys"), "-Q", "-T", "-p", script], d, "known_bit_check"
    )
    need(
        "SAT solving finished - no model found" in report,
        "reachable_or_unexcluded_x",
        "combinational RTL can expose X with known storage/inputs",
    )
    if exhaustive:
        run(
            [
                os.environ.get("YOSYS_BIN", "yosys"),
                "-Q",
                "-T",
                "-p",
                script.split("; sat")[0]
                + f"; sat -set-def-inputs -verify -prove {PREFIX}table_ok {len(exhaustive)}'b"
                + "1" * len(exhaustive),
            ],
            d,
            "reachable_or_unexcluded_x",
        )
    path.unlink()


def _shared(m: Manifest, label: str | None, d: Path, *, frozen=False) -> None:
    files = adapt(m, label, d, frozen=frozen)
    (d / "model").mkdir(exist_ok=frozen)
    opts = "--no-default-translate-off-format --no-synthesis-define --std 1800-2023"
    if m.allow_hierarchical_const:
        opts += " --allow-hierarchical-const"
    for k, v in m.parameters.items():
        need(re.fullmatch(r"[A-Za-z0-9_'()+:-]+", str(v)), "parameter_expression", v)
        opts += f" -G {k}={v}"
    first = f"read_verilog -formal temporal.sv\nread_slang {opts} --top {m.top} {' '.join(files)}\nproc\nwrite_json model/source.json\n"
    yosys(d, "source.ys", first)
    raw = json.loads((d / "model/source.json").read_text())
    top = raw["modules"][m.top]
    ports = {}
    bits = {}
    cells = list(top["cells"].values())
    gclk = set()
    events = set()
    samples = set()
    live = 0
    discard = []
    for p, v in top["ports"].items():
        need(v["direction"] != "inout", "bidirectional_port", p)
        if v["direction"] == "input":
            ports[p] = len(v["bits"])
            if ports[p] == 1:
                bits[tuple(v["bits"])] = p
    aliases = {
        tuple(c["connections"]["Y"]): tuple(c["connections"]["A"])
        for c in cells
        if c["type"] == "$buf"
    }

    def origin(b):
        seen = set()
        b = tuple(b)
        while b in aliases:
            need(b not in seen, "buffer_cycle", b)
            seen.add(b)
            b = aliases[b]
        return b

    # Asynchronous cancellation may depend on external levels, but not on
    # storage or a DUT commit/delta. Trace the entire original combinational cone.
    external = {
        "0",
        "1",
        *(
            bit
            for port in top["ports"].values()
            if port["direction"] == "input"
            for bit in port["bits"]
        ),
    }
    combinational = {}
    for c in cells:
        if c["type"] in (
            "$buf",
            "$not",
            "$logic_not",
            "$logic_and",
            "$logic_or",
            "$and",
            "$or",
            "$eq",
            "$ne",
            "$eqx",
            "$nex",
        ):
            v = c["connections"]
            args = set(v["A"] + v.get("B", []))
            for bit in v["Y"]:
                combinational[bit] = args

    # For modified DUT expressions, prove the operand is independent of the
    # rewrite itself. Never certify a circular "X is unreachable" argument.
    leaves = external | {b for c in cells if c["type"] == "$dff" for b in c["connections"]["Q"]}
    buffers = {
        b: a
        for c in cells
        if c["type"] == "$buf" and len(c["connections"]["Y"]) == len(c["connections"]["A"])
        for b, a in zip(c["connections"]["Y"], c["connections"]["A"])
    }
    for c in cells:
        if c["type"] == PREFIX + "leaf":
            (b,) = c["connections"]["v"]
            seen = set()
            while b in buffers and b not in seen:
                seen.add(b)
                b = buffers[b]
            need(b in leaves, "uncertified_control_operand", c["connections"]["v"])

    rates = {
        b
        for c in m.clocks
        for p in c["rate_inputs"]
        for b in top["ports"].get(p, {}).get("bits", [])
    }
    # Cut only ordinary inputs: rate-input changes commit after the active region.
    certified_external = external - rates

    def external_only(root):
        stack = [(b, False) for b in root]
        active = set()
        while stack:
            b, done = stack.pop()
            if b in certified_external:
                continue
            if done:
                active.remove(b)
                certified_external.add(b)
            elif b in active or b not in combinational:
                return False
            else:
                active.add(b)
                stack.append((b, True))
                stack.extend((v, False) for v in combinational[b])
        return True

    # For language-default initialization only: before the reset pulse DUT
    # storage may really be X. The prefix is observationally disposable only
    # if *all* flops converge on the pulse, including initially known flops
    # that could otherwise capture X. Reject any startup observer not audited
    # here. The first running sample sees the post-release settled state.
    def source_bit(b):
        seen = set()
        while b in buffers and b not in seen:
            seen.add(b)
            b = buffers[b]
        return b

    def reset_erases_storage():
        if m.initialization["kind"] != "reset":
            return False
        reset = top["ports"].get(m.initialization["signal"], {}).get("bits")
        cert = set()
        for c in cells:
            t, v = c["type"], c["connections"]
            if t == PREFIX + "reset_bit":
                if reset == [source_bit(v["r"][0])]:
                    cert.add((source_bit(v["q"][0]), source_bit(v["g"][0])))
            elif t in (PREFIX + "posedge", PREFIX + "negedge"):
                if bits.get(origin(v["sig"])) is None:
                    return False  # no reset-induced delta or derived clock in the prefix
            elif t.startswith(PREFIX) and t.removeprefix(PREFIX) not in {
                "known",
                "leaf",
                "exhaustive",
                "invariant",
                "fair_safe",
                "live_safe",
                "fair_resp",
                "live_resp",
                "fair_guarded_resp",
                "live_guarded_resp",
            }:
                return False
        return all(
            (b, source_bit(c["connections"]["CLK"][0])) in cert
            for c in cells
            if c["type"] == "$dff"
            for b in c["connections"]["Q"]
        )

    reset_certificate = reset_erases_storage()
    for name, c in top["cells"].items():
        t = c["type"]
        v = c["connections"]
        if t in (PREFIX + "immediate_assume", PREFIX + "immediate_cover"):
            need(bits.get(origin(v["clk"])), "derived_sampling_clock", v["clk"])
        if t.startswith(PREFIX + "prefix") or t in {
            PREFIX + k
            for k in (
                "reset_bit",
                "invariant",
                "stored_bit",
                "frozen_bit",
                "symbol_bit",
                "immediate_assume",
                "immediate_cover",
                "known",
                "leaf",
                "exhaustive",
            )
        }:
            continue
        if t.startswith(PREFIX + "live_") and label and "." in label:
            scope = c.get("attributes", {}).get("hdlname", "").split()[:-1]
            if ".".join([m.top, *scope, label.split(".")[-1]]) != label:
                need(re.fullmatch(r"[A-Za-z0-9_.$]+", name), "instance_name", name)
                discard.append(f"delete {m.top}/c:{name}")
                continue
        if t in (PREFIX + "posedge", PREFIX + "negedge"):
            p = bits.get(origin(v["sig"]))
            # event_storage() tracks the input cone but does not classify its
            # leaves as direct async event inputs. Compare the expression itself.
            need(p or external_only(v["sig"]), "derived_event", v["sig"])
            if p and not name.split(".")[-1].startswith(PREFIX + "hist"):
                events.add(p)
            gclk.update(v["gclk"])
        elif t.startswith((PREFIX + "live_", PREFIX + "fair_", PREFIX + "cover_")):
            p = bits.get(origin(v["clk"]))
            need(p, "derived_sampling_clock", v["clk"])
            if t not in (PREFIX + "fair_negsafe", PREFIX + "live_negsafe"):
                samples.add(p)
            live += int(t.startswith(PREFIX + "live_"))
            disable = origin(v["disabled"])
            need(
                external_only(disable),
                "internal_disable",
                disable,
            )
        else:
            need(
                t
                in (
                    "$buf",
                    "$dff",
                    "$mux",
                    "$pmux",
                    "$bmux",
                    "$bwmux",
                    "$demux",
                    "$add",
                    "$sub",
                    "$mul",
                    "$div",
                    "$mod",
                    "$lt",
                    "$le",
                    "$ge",
                    "$gt",
                    "$eq",
                    "$ne",
                    "$eqx",
                    "$nex",
                    "$neg",
                    "$not",
                    "$and",
                    "$or",
                    "$xor",
                    "$xnor",
                    "$logic_not",
                    "$logic_or",
                    "$logic_and",
                    "$reduce_bool",
                    "$reduce_and",
                    "$reduce_or",
                    "$reduce_xor",
                    "$reduce_xnor",
                    "$shl",
                    "$shr",
                    "$sshl",
                    "$sshr",
                    "$shift",
                    "$memrd_v2",
                    "$meminit",
                    "$meminit_v2",
                    "$scopeinfo",
                ),
                "unverified_cell",
                t,
            )
            if t.startswith("$mem"):
                need(
                    not any(
                        "CLK_ENABLE" in k and int(val, 2) for k, val in c["parameters"].items()
                    ),
                    "clocked_memory",
                    t,
                )
            if t == "$dff" and not symbolic(m):
                init = {
                    b
                    for net in top["netnames"].values()
                    for b, x in zip(net["bits"], net.get("attributes", {}).get("init", "")[::-1])
                    if x in "01"
                }
                need(
                    set(v["Q"]) <= init or reset_certificate,
                    "language_default_x",
                    "uninitialized four-state storage cannot be represented as arbitrary known bits",
                )
    need(live == 1, "target_multiplicity", f"{label}: {live} elaborated target monitors")
    for c in cells:
        if c["type"] == "$dff":
            need(set(c["connections"]["CLK"]) <= gclk, "unadapted_clock", c["connections"]["CLK"])
    if m.initialization["kind"] == "reset":
        init = m.initialization
        edge = "posedge" if init["active_level"] else "negedge"
        polarities = {
            c["type"]
            for c in cells
            if c["type"] in (PREFIX + "posedge", PREFIX + "negedge")
            and bits.get(origin(c["connections"]["sig"])) == init["signal"]
        }
        need(polarities == {PREFIX + edge}, "reset_polarity", init["signal"])

    if frozen:
        drivers = [c["connections"]["v"][0] for c in cells if c["type"] == PREFIX + "frozen_bit"]
        expected = []
        for path in json.loads((d / "frozen_vars.json").read_text()):
            wire = top["netnames"].get(path, {}).get("bits", [])
            need(wire, "unassigned_variable_path", path)
            expected.extend(source_bit(b) for b in wire)
        need(
            len(drivers) == len(expected) == len(set(expected)) and set(drivers) == set(expected),
            "unassigned_variable_instance",
            "driver and original instance paths differ",
        )
    try:
        known_bit_check(top, d, {s.split("/c:")[-1] for s in discard})
    except Unsupported as exc:
        if (
            not frozen
            and exc.reason == "reachable_or_unexcluded_x"
            and (d / "frozen_vars.json").exists()
        ):
            return _shared(m, label, d, frozen=True)
        raise
    if not frozen:
        (d / "frozen_vars.json").unlink(missing_ok=True)
    for step in m.initialization.get("steps", []):
        for name in re.findall(r"[A-Za-z_][A-Za-z_0-9$]*", step["assume"]):
            need(not top["ports"].get(name, {}).get("signed"), "signed_startup_operand", name)
    bindings = {p: p if w == 1 else "{>>{" + p + "}}" for p, w in ports.items()}
    net_ports = {}
    driver_bits = {
        b for c in cells if c["type"] == PREFIX + "symbol_bit" for b in c["connections"]["v"]
    }
    for i, path in enumerate(
        json.loads((d / "symbolic_nets.json").read_text())
        if (d / "symbolic_nets.json").exists()
        else []
    ):
        wires = top["netnames"].get(path, {}).get("bits", [])

        resolved = {source_bit(b) for b in wires}
        need(
            wires and resolved <= driver_bits and len(resolved) == len(wires),
            "symbolic_net_driver",
            path,
        )
        driver_bits -= resolved
        port = PREFIX + f"net_{i}"
        need(
            not any(path.split(".")[-1] in (c["inputs"] + c["rate_inputs"]) for c in m.clocks),
            "symbolic_domain_owner",
            path,
        )
        ports[port] = len(wires)
        bindings[port] = path
        net_ports[port] = path
    need(not driver_bits, "symbolic_net_instance", sorted(driver_bits))
    predicates = contracts(m, ports, events, samples, d, net_ports)
    (d / "bind_contract.sv").write_text(
        f"bind {m.top} __vigil_contract __vigil_contract_i("
        + ", ".join(
            [
                *(f".{p}({bindings[p]})" for p in ports),
                *(f".{p}({e})" for p, e in predicates.items()),
            ]
        )
        + ");\n"
    )
    body = f"""read_verilog -formal temporal.sv clock_contract.sv
read_slang {opts} --top {m.top} {' '.join(files)} bind_contract.sv
{chr(10).join(discard)}
delete t:__vigil_known t:__vigil_leaf t:__vigil_exhaustive t:__vigil_reset_bit
chtype -map $eqx $eq -map $nex $ne {m.top}
hierarchy -check -top {m.top}
proc
flatten
check -assert
formalff -clk2ff
setattr -unset replaced_by_gclk
chformal -lower
memory_collect
opt -noff -keepdc
write_json model/lowered.json"""
    yosys(d, "frontend.ys", body)
    mod = json.loads((d / "model/lowered.json").read_text())["modules"][m.top]
    cc = mod["cells"].values()
    need(
        sum(c["type"] == "$live" for c in cc) == 1 and any(c["type"] == "$assume" for c in cc),
        "formal_cells",
        "missing target or environment",
    )


AIGER = """read_json model/lowered.json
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
write_aiger -ascii -zinit -no-startoffset -map model/design.aim model/design.aag"""


def word_division(top: dict) -> None:
    """Use restoring BV division for variable divisors. nuXmv 2.2 IC3 can
    crash interpolating native variable BV division. Constants stay native.
    Operate at the full RTLIL expression width, then truncate only the result.
    """
    cells = top["cells"]
    divisions = [
        (n, c)
        for n, c in cells.items()
        if c["type"] in ("$div", "$mod") and any(isinstance(b, int) for b in c["connections"]["B"])
    ]
    if not divisions:
        return
    variables = [v["bits"] for group in (top["ports"], top["netnames"]) for v in group.values()]
    variables.extend(w for c in cells.values() for w in c["connections"].values())
    next_bit = 1 + max(b for w in variables for b in w if isinstance(b, int))
    serial = 0

    def gate(kind, a, b=None, *, width=None, sel=None, y=None):
        nonlocal next_bit, serial
        if y is None:
            y = list(range(next_bit, next_bit + (width or len(a))))
            next_bit += len(y)
        v = {"A": a, "Y": y}
        params = {"A_WIDTH": len(a), "A_SIGNED": 0, "Y_WIDTH": len(y)}
        if b is not None:
            v["B"] = b
            params.update(B_WIDTH=len(b), B_SIGNED=0)
        if sel is not None:
            v["S"] = sel
            params = {"WIDTH": len(y)}
        name = f"{PREFIX}division_{serial}"
        serial += 1
        cells[name] = {
            "type": "$" + kind,
            "hide_name": 1,
            "attributes": {},
            "connections": v,
            "port_directions": {k: "output" if k == "Y" else "input" for k in v},
            "parameters": {k: f"{i:032b}" for k, i in params.items()},
        }
        return y

    cache = {}
    for name, c in divisions:
        v = c["connections"]
        p = c["parameters"]
        signed = bool(int(p["A_SIGNED"], 2) and int(p["B_SIGNED"], 2))
        w = max(map(len, (v["A"], v["B"], v["Y"])))

        def extend(bits):
            return bits + [bits[-1] if signed else "0"] * (w - len(bits))

        a, b = extend(v["A"]), extend(v["B"])
        key = (tuple(a), tuple(b), signed)
        if key not in cache:
            sa, sb = [a[-1]], [b[-1]]
            if signed:
                a = gate("mux", a, gate("neg", a), sel=sa)
                b = gate("mux", b, gate("neg", b), sel=sb)
            den = b + ["0"]
            r = ["0"] * w
            q = []
            for bit in reversed(a):
                trial = [bit, *r]
                ge = gate("ge", trial, den, width=1)
                r = gate("mux", trial[:w], gate("sub", trial, den)[:w], sel=ge)
                q.extend(ge)
            q.reverse()
            if signed:
                q = gate("mux", q, gate("neg", q), sel=gate("xor", sa, sb))
                r = gate("mux", r, gate("neg", r), sel=sa)
            cache[key] = q, r
        bits = cache[key][int(c["type"] == "$mod")]
        del cells[name]
        gate("pos", bits[: len(v["Y"])], y=v["Y"])


def _word(m: Manifest, d: Path) -> None:
    from .btor2_to_vmt import convert_btor2_to_vmt

    design = json.loads((d / "model/lowered.json").read_text())
    top = design["modules"][m.top]
    word_division(top)
    groups = {"live": [], "fair": []}
    for name, c in list(top["cells"].items()):
        k = c["type"][1:]
        if k not in (*groups, "cover", "print"):
            continue
        if k in groups:
            names = []
            for field in ("EN", "A"):
                p = f"{PREFIX}{k}_{field.lower()}_{len(groups[k])}"
                bits = c["connections"][field]
                need(len(bits) == 1 and p not in top["netnames"], "obligation_port", p)
                top["ports"][p] = {"direction": "output", "bits": bits}
                top["netnames"][p] = {"hide_name": 0, "attributes": {}, "bits": bits}
                names.append(p)
            groups[k].append(tuple(names))
        del top["cells"][name]
    dump(d / "model/word.json", design)
    yosys(d, "btor.ys", "read_json model/word.json\nopt_clean\nwrite_btor -v model/design.btor2")
    convert_btor2_to_vmt(
        d / "model/design.btor2", d / "model/design.vmt", groups["live"], groups["fair"]
    )
    for suffix, opt in [("wl", ""), ("wl_ia", " -a 1")]:
        (d / f"verify_{suffix}.commands").write_text(
            f"read_vmt_model -i model/design.vmt\ngo_msat\ncheck_ltlspec_ic3 -i{opt}\nquit\n"
        )


def convert_case(
    manifest: Manifest | str | Path,
    out_dir: str | Path,
    target: str,
    assertion: str | None = None,
    *,
    cover: bool = False,
) -> ConversionResult:
    out = Path(out_dir).resolve()
    if out.is_relative_to(BENCHMARK):
        raise ValueError(f"output inside benchmark: {out}")
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("conversion requires an empty output directory")
    if target not in ("sby", "nuxmv-bit", "nuxmv-word"):
        raise ValueError(f"unknown backend: {target}")
    with TemporaryDirectory(dir=out) as tmp:
        d = Path(tmp)
        try:
            m = manifest if isinstance(manifest, Manifest) else load_manifest(manifest)
            if assertion is None:
                need(m.targets == "all" or len(m.targets) == 1, "select_one_target", m.targets)
                assertion = None if m.targets == "all" else m.targets[0]
            need(m.targets == "all" or assertion in m.targets, "unselected_target", assertion)
            _shared(m, assertion, d)
            if target == "nuxmv-word":
                _word(m, d)
            elif target == "sby":
                config = "[options]\nmode live\nmulticlock on\n\n[engines]\naiger suprove\n"
                if cover:
                    config = "[tasks]\nlive\ncover\n\n[options]\nlive: mode live\ncover: mode cover\nmulticlock on\n\n[engines]\nlive: aiger suprove\ncover: smtbmc z3\n"
                (d / "case.sby").write_text(
                    config + "\n[script]\nread_json lowered.json\n\n[files]\nmodel/lowered.json\n"
                )
            else:
                yosys(d, "aiger.ys", AIGER)
                for name, k in [("klive", 1), ("rlive", 2), ("l2s", 0)]:
                    (d / f"verify_{name}.commands").write_text(
                        f"read_aiger_model -i model/design.aag\nencode_variables\nbuild_boolean_model\ncheck_ltlspec_ic3 -K {k}\nquit\n"
                    )
            result = ConversionResult("OK")
            for p in d.iterdir():
                p.rename(out / p.name)
        except Unsupported as e:
            result = ConversionResult("UNSUPPORTED", e.reason, e.detail)
        except (KeyError, IndexError) as e:
            result = ConversionResult("UNSUPPORTED", "unrecognized_frontend_node", str(e))
        except ManifestError as e:
            result = ConversionResult("UNSUPPORTED", "manifest", str(e))
        except (ValueError, OSError, ImportError, subprocess.TimeoutExpired) as e:
            result = ConversionResult("UNSUPPORTED", type(e).__name__, str(e))
    dump(out / "conversion.json", dict(asdict(result), backend=target, assertion=assertion))
    return result
