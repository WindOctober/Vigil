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
from .sv_adapter import PREFIX, Adapter, Unsupported, adapt, contracts, need, run, symbolic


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


@dataclass
class EdgeSchedule:
    clock: str
    rising: bool
    fixed: dict[str, int]
    # One value per input per boundary. Repeated symbolic names denote the
    # *same* prefix input, including across nonadjacent observations.
    prefix: list[dict[str, str]]
    cancel_slot: bool
    async_reset: str | None = None


# Fully combinational cells certified by the source audit. Memory and all
# state-bearing primitives have separate checks at their respective cuts.
_COMB = frozenset(
    """$buf $mux $pmux $bmux $bwmux $demux $add $sub $mul $div $mod
    $lt $le $ge $gt $eq $ne $eqx $nex $neg $not $and $or $xor $xnor $logic_not
    $logic_or $logic_and $reduce_and $reduce_or $reduce_bool $reduce_xor $reduce_xnor
    $shl $shr $sshl $sshr $shift $scopeinfo""".split()
)


def edge_schedule(m, top, ports, events, source_bit, external_only):
    """Sufficient conditions for quotienting by the unique sampling edge.

    Check *elaborated* consumers, including bound monitors and history cells;
    names or the number of clock declarations alone are not a certificate.
    """
    if len(m.clocks) != 1:
        return None
    c = m.clocks[0]
    if c["rate_inputs"] or "interval" in c:
        return None
    clk = c["signal"]
    inputs = {
        v["bits"][0]: p
        for p, v in top["ports"].items()
        if v["direction"] == "input" and len(v["bits"]) == 1
    }
    clkbit = top["ports"][clk]["bits"][0]
    fixed = {r["signal"]: 1 - r["active_level"] for r in m.resets if m.reset_mode == "locked"}
    cells = top["cells"].values()
    # The boundary state is made of FFs (and immutable ROMs). Do not cut
    # away an initialization predicate attached to a non-storage net.
    storage = {b for cell in cells if cell["type"] == "$dff" for b in cell["connections"]["Q"]}
    if any(
        b != x and source_bit(b) not in storage
        for net in top["netnames"].values()
        for b, x in zip(net["bits"], net.get("attributes", {}).get("init", "")[::-1])
        if x in "01"
    ):
        return None
    drivers = {
        b: cell
        for cell in cells
        for p, bs in cell["connections"].items()
        if cell["port_directions"][p] == "output"
        for b in bs
    }

    def literal(bit):
        """Only a wire, inversion or scalar comparison to a Boolean literal."""
        b = source_bit(bit)
        flip = 0
        seen = set()
        while b not in inputs and b not in seen and b in drivers:
            seen.add(b)
            cell = drivers[b]
            k = cell["type"]
            v = cell["connections"]
            if len(v.get("A", [])) != 1 or len(v.get("Y", [])) != 1:
                break
            a = source_bit(v["A"][0])
            if k in ("$not", "$logic_not"):
                flip ^= 1
            elif k in ("$eq", "$eqx", "$ne", "$nex") and len(v["B"]) == 1:
                y = source_bit(v["B"][0])
                if a in ("0", "1"):
                    a, y = y, a
                if y not in ("0", "1"):
                    break
                flip ^= int(y == "0") ^ int(k in ("$ne", "$nex"))
            else:
                break
            b = a
        if b in inputs:
            return inputs[b], 1 ^ flip
        return None

    input_words = {
        tuple(v["bits"]): p for p, v in top["ports"].items() if v["direction"] == "input"
    }
    for cell in cells:
        if cell["type"] == PREFIX + "invariant":
            b = source_bit(cell["connections"]["cond"][0])
            inv = literal(b)
            # Equal-width packed input === an elaborated, fully known constant.
            # Never reinterpret a source literal or parameter as a Python int.
            gate = drivers.get(b, {})
            if not inv and gate.get("type") in ("$eqx", "$eq"):
                args = gate["connections"]
                for x, y in [("A", "B"), ("B", "A")]:
                    word = tuple(source_bit(bit) for bit in args[x])
                    bits = args[y]
                    if word in input_words and len(word) == len(bits) and set(bits) <= {"0", "1"}:
                        inv = input_words[word], int("".join(reversed(bits)), 2)
            if not inv or inv[0] == clk or fixed.get(inv[0], inv[1]) != inv[1]:
                return None
            fixed[inv[0]] = inv[1]
    if any(
        v["direction"] == "output" and any(source_bit(b) == clkbit for b in v["bits"])
        for v in top["ports"].values()
    ):
        return None
    # Two scalar environment pins, no startup or other free data. clocking.rs
    # holds the direct async pin on both toggles, irrespective of change_phase.
    other = events - {clk}
    async_reset = (
        next(iter(other))
        if (
            len(other) == 1
            and set(ports) == events
            and all(w == 1 for w in ports.values())
            and not fixed
            and m.initialization["kind"] in ("source", "symbolic")
        )
        else None
    )
    cancel_slot = False
    polarities = set()
    for cell in cells:
        k, v = cell["type"], cell["connections"]
        if k == "$buf" and len(v["A"]) == len(v["Y"]):
            continue  # fanout below follows individual buffer bits
        allowed = None
        if k in (PREFIX + "posedge", PREFIX + "negedge"):
            b = source_bit(v["sig"][0])
            if b == clkbit:
                allowed = "sig"
                polarities.add(k == PREFIX + "posedge")
            else:
                lit = literal(b)
                if (
                    b not in ("0", "1")
                    and not (lit and lit[0] in fixed)
                    and not (async_reset and inputs.get(b) == async_reset)
                ):
                    return None
        elif k.startswith(
            tuple(PREFIX + t for t in ("live_", "cover_", "fair_", "prefix", "immediate_"))
        ):
            if source_bit(v["clk"][0]) != clkbit:
                return None
            allowed = "clk"
            polarities.add(not k.endswith("_negsafe"))
            if "disabled" in v:
                b = source_bit(v["disabled"][0])
                lit = literal(b)
                if b not in ("0", "1") and not (lit and lit[0] in fixed):
                    # Without change_phase an inter-edge pulse can abort a thread.
                    # With a single change slot, every intermediate valuation
                    # equals one endpoint. Apply its cancellation before sampling.
                    if not async_reset and ("change_phase" not in c or not external_only([b])):
                        return None
                    cancel_slot = True
        if any(
            source_bit(b) == clkbit
            for p, bs in v.items()
            if p != allowed and cell["port_directions"][p] == "input"
            for b in bs
        ):
            return None
    if len(polarities) != 1:
        return None
    rising = polarities.pop()
    init = m.initialization
    kind = init["kind"]
    if kind in ("symbolic", "source"):
        return EdgeSchedule(clk, rising, fixed, [], cancel_slot, async_reset)

    # Exact finite-prefix composition, not a reset-erasure argument. Limit
    # expansion and decline predicates other than conjunctions of scalar pins.
    if kind == "reset":
        rst, active = init["signal"], init["active_level"]
        levels = [{rst: x} for x in (1 - active, active, 1 - active)]
        holds = [[], ports.keys() - {rst}, ports.keys() - {rst}]
    else:
        levels = []
        holds = []
        for step in init["steps"]:
            frame = {}
            for term in step["assume"].split("&&"):
                match = re.fullmatch(r"\s*([A-Za-z_]\w*)\s*==\s*([01])\s*", term)
                if not match or ports.get(match[1]) != 1 or match[1] in frame:
                    return None
                frame[match[1]] = int(match[2])
            levels.append(frame)
            holds.append(step["hold"])
    if not 2 <= len(levels) <= 8:
        return None
    # The first running sample may use independent data iff some legal start
    # phase allows a data-change slot before it. Other initial phases then
    # contribute only subsets. A reset-only prefix holds an unobserved clock.
    sample_phase = 1 if rising else 3
    for phase in range(4):
        if phase != c.get("initial_phase", phase) or phase // 2 != levels[-1].get(clk, phase // 2):
            continue
        slots = [(phase + j) % 4 for j in range((sample_phase - phase) % 4)]
        if any(p in (0, 2) and p == c.get("change_phase", p) for p in slots):
            break
    else:
        return None
    if kind == "reset":
        for level in levels:
            level[clk] = phase // 2
    for p, x in fixed.items():
        if levels[-1].get(p, x) != x:
            return None
        levels[-1][p] = x
    if any(not events <= level.keys() or clk not in level for level in levels):
        return None
    # Equivalence classes of held samples, with constants propagated in BOTH
    # directions (a predicate on the last frame can constrain the first).
    prefix = [{} for _ in levels]
    for idx, p in enumerate(ports):
        start = 0
        for j in range(1, len(levels) + 1):
            if j < len(levels) and (
                p in holds[j]
                or kind == "sequence"
                and p not in events
                and any(levels[j - 1][e] != levels[j][e] for e in events)
            ):
                continue
            values = {level[p] for level in levels[start:j] if p in level}
            if len(values) > 1:
                return None
            value = f"{ports[p]}'d{values.pop()}" if values else f"{PREFIX}free_{idx}_{start}"
            for frame in prefix[start:j]:
                frame[p] = value
            start = j
    return EdgeSchedule(clk, rising, fixed, prefix, cancel_slot)


def compose_edge(m, d, top, schedule, net_ports, discard, source_bit):
    """Compose the validated RTL + monitor equations; do not retime DUT flops.

    Cut every microstep FF into a Q/D port pair. Thread D into Q first on
    the settled observation, then on the active/NBA commit. Yosys eliminates
    the now combinational sample caches. A finite startup, if present, is
    the same composition from the *original* initial Q, on one prefix tick.

    In clocking.rs every non-rate input is held at the selected edge and at
    least one common non-edge slot separates consecutive samples. Thus every
    sequence of macro inputs expands to a legal waveform. For the edge-only
    schedules, deleting the other slots cannot change DUT state or clock-indexed
    history; the disable certificate accounts for an off-edge abort. In the
    unlocked-async schedule those slots CAN change state. Compose all of them,
    conjoin their assumptions and disjoin visits to each justice predicate
    separately. This preserves sampling and acceptance, not delta-cycle depth.
    """

    for command in discard:
        del top["cells"][command.split("/c:")[-1]]
    # Symbolic net drivers participate in exactly the same startup holds as
    # ordinary pins. Connect their driver bits (not possibly buffered aliases).
    for p, path in net_ports.items():
        bs = [source_bit(b) for b in top["netnames"][path]["bits"]]
        top["ports"][p] = {"direction": "input", "bits": bs}
        top["netnames"][p] = {"bits": bs, "hide_name": 0, "attributes": {}}
    for n, c in list(top["cells"].items()):
        if c["type"] in {
            PREFIX + x for x in ("known", "leaf", "exhaustive", "reset_bit", "symbol_bit")
        }:
            del top["cells"][n]
    dump(d / "model/edge_source.json", {"modules": {m.top: top}})
    # Reuse the exact same monitor definitions, with scheduler bits exposed
    # as two explicit pins. Never rewrite a source expression or DUT flop.
    timing = PREFIX + "edge_timing"
    helpers = Adapter(m, None)
    helpers.timebase = f"wire settled,running; {timing} timing(settled,running);\n"
    for t in sorted({c["type"] for c in top["cells"].values() if c["type"].startswith(PREFIX)}):
        helpers.helper(t.removeprefix(PREFIX))
    (d / "edge_helpers.sv").write_text(
        f"module {timing}(output s,r); endmodule\n" + "\n".join(helpers.helpers.values())
    )
    yosys(
        d,
        "edge.ys",
        f"""read_verilog -formal edge_helpers.sv
read_json model/edge_source.json
chtype -map $eqx $eq -map $nex $ne {m.top}
hierarchy -check -top {m.top}
proc
flatten
check -assert
formalff -clk2ff
setattr -unset replaced_by_gclk
chformal -lower
memory_collect
opt_clean
write_json model/micro.json""",
    )
    micro = json.loads((d / "model/micro.json").read_text())["modules"][m.top]
    # Use synthetic port names even for source outputs (which can alias inputs).
    orig = micro["ports"]
    micro["ports"] = {}
    micro["attributes"] = {}
    arg = {}
    wrapper = []
    constants = {}
    state = []
    banks = []
    nxt = []
    checks = []
    outputs = {}
    init = {
        b: x
        for net in micro["netnames"].values()
        for b, x in zip(net["bits"], net.get("attributes", {}).pop("init", "")[::-1])
        if x in "01"
    }

    def port(direction, bs):
        p = f'{PREFIX}arg{len(micro["ports"])}'
        micro["ports"][p] = {"direction": direction, "bits": bs}
        micro["netnames"][p] = {"bits": bs, "attributes": {}, "hide_name": 0}
        return p

    for p, v in orig.items():
        field = port(v["direction"], v["bits"])
        (arg if v["direction"] == "input" else outputs)[p] = field
    consumed = {
        b
        for c in micro["cells"].values()
        for p, v in c["connections"].items()
        if c["port_directions"][p] == "input"
        for b in v
    }
    consumed.update(b for v in orig.values() if v["direction"] == "output" for b in v["bits"])
    for name, c in list(micro["cells"].items()):
        k, v = c["type"], c["connections"]
        if k == "$ff":
            banks.append((len(state), v["Q"]))
            state += v["Q"]
            nxt += v["D"]
        elif k == timing:
            constants[port("input", v["s"])] = "settled"
            constants[port("input", v["r"])] = "running"
        elif k == "$anyconst":
            field = port("input", v["Y"])
            constants[field] = field
            wrapper.append(f'(* anyconst *) reg [{len(v["Y"])-1}:0] {field};')
        elif k in ("$assume", "$live", "$fair", "$cover"):
            if k in ("$live", "$fair"):
                need(v["EN"] == ["1"], "conditional_justice", name)
            checks.append((k[1:], port("output", v["A"]), port("output", v["EN"])))
        else:
            # After formalff the dummy procedural clock is unobserved. No
            # nondeterministic per-microstep source may slip past the pin map.
            if k != "$anyseq":
                # State must be threaded through the cut, never independently
                # instantiated in each microstep. Only read-only async ROMs.
                need(
                    k in _COMB
                    or k == "$shiftx"
                    or k == "$mem_v2"
                    and all(int(c["parameters"][p], 2) == 0 for p in ("WR_PORTS", "RD_CLK_ENABLE")),
                    "edge_step_cell",
                    k,
                )
                continue
            need(not consumed.intersection(v["Y"]), "edge_internal_input", name)
        del micro["cells"][name]
    qbits = set(state)
    need(
        all(b in qbits or b == x for b, x in init.items()),
        "edge_initial_net",
        "initial condition outside the microstep state cut",
    )
    # A dummy constant bit also handles combinational designs uniformly.
    w = max(1, len(state))
    qp = port("input", state) if state else None
    dp = port("output", nxt) if state else None
    wrapper.append(f"wire [{w-1}:0] {PREFIX}q, {PREFIX}next_q;")
    # Keep word boundaries. A monolithic state register would pin dead
    # sample-cache lanes and needlessly couple independent VMT state words.
    for offset, bits in banks:
        width = len(bits)
        part = f"[{offset} +: {width}]"
        name = f"{PREFIX}bank{offset}"
        initval = "".join(init.get(b, "x") for b in reversed(bits))
        wrapper.append(
            f"reg [{width-1}:0] {name}={width}'b{initval}; "
            f"assign {PREFIX}q{part}={name}; "
            f"always @($global_clock) {name}<={PREFIX}next_q{part};"
        )
    dump(d / "model/step.json", {"modules": {PREFIX + "step": micro}})
    first = PREFIX + "first" if schedule.prefix or schedule.async_reset else "1'b0"
    if schedule.prefix or schedule.async_reset:
        wrapper.append(f"reg {first}=1; always @($global_clock) {first}<=0;")
    pin_names = {p: f"{PREFIX}pin{i}" for i, p in enumerate(orig)}
    aliases = []
    for p, v in orig.items():
        pin = pin_names[p]
        rtl = f"\\{p} "
        aliases.append(f'wire [{len(v["bits"])-1}:0] {pin};')
        lhs, rhs = (pin, rtl) if v["direction"] == "input" else (rtl, pin)
        aliases.append(f"assign {lhs}={rhs};")
    serial = 0
    sampled_checks = {}

    def step(q, pins, settled, running, *, idle=False, visit=None, observe=False):
        nonlocal serial
        serial += 1
        binding = {arg[p]: v for p, v in pins.items()}
        for p, s in constants.items():
            binding[p] = (
                "1'b" + str(int(settled if s == "settled" else running))
                if s in ("running", "settled")
                else s
            )
        after = f"{PREFIX}d{serial}"
        if qp:
            binding[qp] = q
            binding[dp] = after
            wrapper.append(f"wire [{w-1}:0] {after};")
        for typ, a, en in checks:
            if typ in ("live", "fair") and visit is None and (idle or not (running and settled)):
                continue
            for field in (a, en):
                binding[field] = f"{field}_{serial}"
                wrapper.append(f"wire {binding[field]};")
            enable = binding[en]
            value = binding[a]
            guard = visit if visit is not None else (f"!{first}" if running else first)
            if typ in ("assume", "cover"):
                # One reachability goal per original cover, not one (often
                # unreachable) goal per intermediate microstep. Conversely
                # every enabled assumption in the composition must hold.
                term = (
                    f"({guard} && {enable} && {value})"
                    if typ == "cover"
                    else f"(!({guard} && {enable}) || {value})"
                )
                sampled_checks.setdefault((typ, a), []).append(term)
            elif visit is not None:
                # GF over the expanded trace iff infinitely many blocks visit A.
                sampled_checks.setdefault((typ, a), []).append(f"({visit} && {value})")
            else:
                op = "assert" if typ == "live" else "assume"
                wrapper.append(f"always @* if({enable}) {op} property(s_eventually({value}));")
        if observe or (visit is None and running and settled and not idle):
            binding.update({field: pin_names[p] for p, field in outputs.items()})
        args = ", ".join(f".{p}({v})" for p, v in binding.items())
        wrapper.append(f"{PREFIX}step {PREFIX}u{serial}({args});")
        return after if qp else q

    clk = schedule.clock
    names = {p: pin_names[p] for p in arg}
    pins = names.copy()
    for p, x in schedule.fixed.items():
        pins[p] = f"{len(orig[p]['bits'])}'d{x}"
        wrapper.append(f"always @* if(!{first}) assume({names[p]}=={pins[p]});")

    def level(x):
        return {**pins, clk: f"1'b{int(x)}"}

    before = PREFIX + "q"
    if schedule.async_reset:
        # Rotate the four phases so slot 0 starts immediately after a sample.
        # Between samples the waveform is prev -> mid -> mid -> pin -> pin.
        # On the very first block start at EXACTLY the configured (or freely
        # chosen) phase, with an independent initial level; no phantom edge.
        rst = schedule.async_reset

        def wire(name):
            return PREFIX + "async_" + name

        mid, prev, start, init = map(wire, ("mid", "prev", "start", "init"))
        phase = m.clocks[0].get("initial_phase")
        wrapper.extend(
            [
                f"(* anyseq *) reg {mid}, {init};",
                f"reg {prev}; always @($global_clock) {prev}<={pins[rst]};",
                f"(* anyseq *) reg [1:0] {start};"
                if phase is None
                else f"wire [1:0] {start}=2'd{(phase - 2*int(schedule.rising)) % 4};",
            ]
        )
        last = pins[rst]
        middle = f"({first} && {start}!=0 ? {init} : {mid})"
        levels = [f"({first} ? {init} : {prev})", middle, middle, last, last]
        polar = [schedule.rising] * 2 + [not schedule.rising] * 2 + [schedule.rising]
        after = before
        for i in range(4):
            visit = f"(!{first} || {start}<={i})" if i < 3 else "1'b1"
            # In slot 3 rst is held. When starting in slot 3, its only level
            # is the unrestricted sample pin itself. Each non-skipped pair
            # uses the original settled/preponed and active/NBA equations.
            q = step(
                after, {**level(polar[i]), rst: levels[i]}, True, True, visit=visit, observe=i == 3
            )
            end = step(q, {**level(polar[i + 1]), rst: levels[i + 1]}, False, True, visit=visit)
            if i < 3 and qp:
                joined = f"{PREFIX}slot{i}"
                wrapper.append(f"wire [{w-1}:0] {joined}={visit} ? {end} : {after};")
                after = joined
            else:
                after = end
    elif schedule.cancel_slot:
        # An idle pair has no edge. Its only persistent monitor effect is
        # idempotent disable/abort; caches are resampled on the real edge.
        idle_pins = level(not schedule.rising)
        before = step(
            step(before, idle_pins, True, True, idle=True), idle_pins, False, True, idle=True
        )
    if not schedule.async_reset:
        sample = step(before, level(not schedule.rising), True, True)
        after = step(sample, level(schedule.rising), False, True)
    if schedule.prefix:
        free = {
            v: len(orig[p]["bits"])
            for frame in schedule.prefix
            for p, v in frame.items()
            if v.startswith(PREFIX + "free_")
        }
        wrapper.extend(f"(* anyseq *) reg [{n-1}:0] {p};" for p, n in free.items())
        q = PREFIX + "q"
        for before, end in zip(schedule.prefix, schedule.prefix[1:]):
            q = step(step(q, before, True, False), end, False, False)
        after = f"{first} ? {q} : {after}"
    for (typ, _), terms in sampled_checks.items():
        if typ in ("live", "fair"):
            op = "assert" if typ == "live" else "assume"
            wrapper.append(f"always @* {op} property(s_eventually({' || '.join(terms)}));")
            continue
        joiner = " || " if typ == "cover" else " && "
        wrapper.append(f"always @* {typ}({joiner.join(terms)});")
    wrapper.append(f"assign {PREFIX}next_q={after};")
    # All generated identifiers use the adapter-reserved prefix.
    decl = ", ".join(f'{v["direction"]} [{len(v["bits"])-1}:0] \\{p} ' for p, v in orig.items())
    (d / "edge_wrapper.sv").write_text(
        f"module {m.top}({decl});\n"
        + "\n".join(aliases)
        + "\n"
        + "\n".join(wrapper)
        + "\nendmodule\n"
    )
    yosys(
        d,
        "frontend.ys",
        f"""read_json model/step.json
read_verilog -formal edge_wrapper.sv
hierarchy -check -top {m.top}
proc
flatten
opt -noff -keepdc
check -assert
chformal -lower
write_json model/lowered.json""",
    )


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
                t in _COMB or t in ("$dff", "$memrd_v2", "$meminit", "$meminit_v2"),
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
    schedule = edge_schedule(m, top, ports, events, source_bit, external_only)
    if schedule is not None:
        compose_edge(m, d, top, schedule, net_ports, discard, source_bit)
        for fname in ("clock_contract.sv", "init_contract.sv"):
            (d / fname).unlink()
        mod = json.loads((d / "model/lowered.json").read_text())["modules"][m.top]
        need(
            sum(c["type"] == "$live" for c in mod["cells"].values()) == 1,
            "formal_cells",
            "missing target",
        )
        return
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


# Split vector choices before mark/sweep. In particular write_aiger otherwise
# synthesizes a frozen latch and an init mux for EVERY lane of an anyconst,
# even when only one bit feeds a formal root. Never hash the leaves together.
_CHOICE_MAP = "\n".join(
    f"""(* techmap_celltype = "${kind}" *) module split_{kind} #(parameter WIDTH=1)(output [WIDTH-1:0] Y);
    genvar i; for(i=0; i<WIDTH; i=i+1) \\${kind} #(.WIDTH(1)) lane(.Y(Y[i]));
endmodule"""
    for kind in ("anyconst", "anyseq")
)

BIT_LOWER = f"""read_json model/lowered.json
chformal -cover -remove
delete -output
formalff -ff2anyinit
opt -full
techmap
opt -fast
memory_map -formal
opt -noff -keepdc
simplemap
dffunmap
aigmap
opt_expr -keepdc
opt_merge t:$_AND_ t:$_NOT_
design -push
read_verilog -icells <<EOF
{_CHOICE_MAP}
EOF
design -stash vigil_lanes
design -pop
techmap -max_iter 1 -map %vigil_lanes t:$anyconst t:$anyseq %u r:WIDTH>1 %i
formalff -anyinit2ff -fine
opt_clean
formalff -ff2anyinit
"""

# opt_clean marks from output/kept nets and side-effect cells (all formal
# pins), recursively through their drivers INCLUDING FF D pins. Split vector
# anyinit at the cut: an unused lane must not retain its whole next-state
# cone. ONLY mark/sweep runs before restoring anyinit witness semantics. opt_merge
# hashes combinational gates only; anyinit and independent PIs are leaves.
AIGER = (
    BIT_LOWER
    + """write_aiger -ascii -zinit -no-startoffset -map model/design.aim model/design.aag"""
)


def _bit(d):
    yosys(d, "aiger.ys", AIGER)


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
    # As in the bit backend, the roots are formal constraints and obligations,
    # not debug outputs. Keep the underlying nets if they feed those roots.
    top["ports"] = {p: v for p, v in top["ports"].items() if v["direction"] != "output"}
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
        d / "model/design.btor2",
        d / "model/design.vmt",
        groups["live"],
        groups["fair"],
        sliced_path=d / "model/design.btor2",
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
                # SBY writes its own binary AIG, aim and ywmap together. Feed
                # its live task the swept netlist, NOT a renumbered external
                # AAG with stale witness maps. Cover retains its original roots.
                yosys(d, "live.ys", BIT_LOWER + "write_rtlil model/live.il")
                script = (
                    "live: read_rtlil live.il\ncover: read_json lowered.json"
                    if cover
                    else "read_rtlil live.il"
                )
                (d / "case.sby").write_text(
                    config
                    + "\n[script]\n"
                    + script
                    + "\n\n[files]\nmodel/live.il\nmodel/lowered.json\n"
                )
            else:
                _bit(d)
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
