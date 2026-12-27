"""Discover and bind one-bit Liberty state elements by behavior.

The state convention is the first variable in ff()/latch(). Physical D and Q
may both be complemented. Timing closure and clock-tree synthesis are separate
from the logical binding performed here.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
import gzip
import itertools
import math
from pathlib import Path
import re

import techlib

_ID = re.compile(r"[a-zA-Z_][a-zA-Z_0-9$]*")
_SIGNAL = re.compile(_ID.pattern + r"(?:\[\d+\])?")
_ZERO, _ONE = "1'b0", "1'b1"


def _name(value):
    if not isinstance(value, str) or not _ID.fullmatch(value):
        raise ValueError(f"expected simple identifier, got {value!r}")
    return value


def _signal(value, output=False):
    if not output and value in (_ZERO, _ONE):
        return value
    if not isinstance(value, str) or not _SIGNAL.fullmatch(value):
        raise ValueError(f"expected scalar signal, got {value!r}")
    return value


def _flag(obj, key, default=True):
    value = obj.get(key, default)
    if type(value) is not bool:
        raise ValueError(f"{key} must be boolean")
    return value


def _liberty(path):
    raw = Path(path).read_bytes()
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    return techlib._parse(raw.decode("utf-8-sig", errors="replace"))


def _yes(attrs, key):
    return attrs.get(key, "").lower() in ("true", "1")


@dataclass(frozen=True)
class StateCell:
    name: str
    kind: str
    area: float
    inputs: tuple[str, ...]
    outputs: tuple[str, ...]
    clock: str
    clock_positive: bool
    d: str | None = None
    data_positive: bool = True
    q: str | None = None
    qn: str | None = None
    enable: str | None = None
    enable_positive: bool = True
    clear: str | None = None
    clear_positive: bool = True
    preset: str | None = None
    preset_positive: bool = True
    conflict: int | None = None
    scan: str | None = None
    scan_positive: bool = True
    test: str | None = None


@dataclass(frozen=True)
class _Gate:
    name: str
    area: float
    args: tuple[str, ...]
    output: str


@dataclass(frozen=True)
class StateLibrary:
    cells: dict[str, StateCell]
    skipped: dict[str, str]
    gates: dict[str, _Gate]
    corners: tuple[str, ...]
    _plans: dict = field(default_factory=dict, repr=False, compare=False)


def _literal(expr, pins):
    table = techlib.logic(expr, pins)
    for pin in pins:
        for positive in (True, False):
            if table == techlib.logic(pin if positive else "!" + pin, pins):
                return pin, positive
    raise ValueError("expected a pin or its complement")


def _gate_cell(base, attrs, children, pins):
    kind = attrs["clock_gating_integrated_cell"]
    if kind not in (
        "latch_posedge",
        "latch_negedge",
        "latch_posedge_precontrol",
        "latch_negedge_precontrol",
    ):
        raise ValueError("unsupported integrated clock gate")
    pos = kind.startswith("latch_posedge")

    def role(key):
        found = [p for p, a in pins.items() if _yes(a, "clock_gate_" + key + "_pin")]
        if len(found) != 1:
            raise ValueError("missing or ambiguous clock gate " + key)
        return found[0]

    clk, en, out = role("clock"), role("enable"), role("out")
    test = role("test") if kind.endswith("_precontrol") else None
    args = [clk, en] + ([test] if test else [])
    if sorted(args) != list(base["inputs"]) or base["outputs"] != (out,):
        raise ValueError("unsupported clock gate pin roles")
    # Check both the transparent and opaque phases of the declared state table.
    tables = children.get("statetable", [])
    if len(tables) != 1:
        raise ValueError("clock gate requires a state table")
    labels, table, _ = tables[0]
    names = labels.split()
    ext, states = names[: len(args)], names[len(args) :]
    if sorted(ext) != sorted(args) or not states:
        raise ValueError("inconsistent clock gate state variables")
    state = states[0]
    fn = pins[out].get("state_function", "")
    op = "&" if pos else "|!"
    if techlib.logic(fn, (clk, state)) != techlib.logic(clk + op + state, (clk, state)):
        raise ValueError("unsupported gated output function")
    rows = [row.split(":") for row in table.get("table", "").split(",")]
    if any(
        len(r) != 3
        or len(r[0].split()) != len(ext)
        or set(r[1].split()) != {"-"}
        or not r[2].split()
        for r in rows
    ):
        raise ValueError("unsupported gate state table")
    for bits in itertools.product("LH", repeat=len(ext)):
        val = dict(zip(ext, bits))
        found = {
            r[2].split()[0] for r in rows if all(t in (b, "-") for t, b in zip(r[0].split(), bits))
        }
        desired = (
            "N"
            if (val[clk] == "H") == pos
            else "H" if val[en] == "H" or val.get(test) == "H" else "L"
        )
        if found != {desired}:
            raise ValueError("unsupported gate control semantics")
    return StateCell(
        **base, kind="clock_gate", clock=clk, clock_positive=pos, enable=en, test=test, q=out
    )


def _parse_state(name, attrs, children, area):
    groups = children.get("pin", ())
    pins = {_name(p): a for p, a, _ in groups}
    if len(pins) != len(groups) or any(
        a.get("direction") not in ("input", "output", "internal") or "three_state" in a
        for a in pins.values()
    ):
        raise ValueError("unsupported state pin")
    inputs, outputs = (
        tuple(sorted(p for p in pins if pins[p]["direction"] == direction))
        for direction in ("input", "output")
    )
    base = dict(name=name, area=area, inputs=inputs, outputs=outputs)
    if "clock_gating_integrated_cell" in attrs:
        return _gate_cell(base, attrs, children, pins)
    forms = [child for child in children if child != "pin"]
    if len(forms) != 1 or forms[0] not in ("ff", "latch") or len(children[forms[0]]) != 1:
        raise ValueError("requires exactly one scalar ff or latch")
    kind = forms[0]
    var, a, _ = children[kind][0]
    states = var.split()
    if len(states) != 2 or len(set(states + list(inputs))) != len(inputs) + 2:
        raise ValueError("unsupported state variables")
    if "clocked_on_also" in a or "enable_also" in a:
        raise ValueError("multiple clocks or enables")
    clock, pos = _literal(a.get("clocked_on" if kind == "ff" else "enable", ""), inputs)
    used = [clock]
    for key in ("clear", "preset"):
        if key in a:
            pin, positive = _literal(a[key], inputs)
            base.update({key: pin, key + "_positive": positive})
            used.append(pin)
    if len(set(used)) != len(used):
        raise ValueError("state controls share a pin")
    both = a.get("clear_preset_var1"), a.get("clear_preset_var2")
    base["conflict"] = {("L", "H"): 0, ("H", "L"): 1}.get(both)
    q, qn = map(_name, states)
    for p in outputs:
        fn = pins[p].get("function", "")
        var, positive = _literal(fn, states)
        key = "q" if (var == q) == positive else "qn"
        if key in base:
            raise ValueError("duplicate state output")
        base[key] = p
    if not outputs:
        raise ValueError("missing state output")
    data = tuple(p for p in inputs if p not in used)
    if not 1 <= len(data) <= 4:
        raise ValueError("unsupported data pin count")
    expr = a.get("next_state" if kind == "ff" else "data_in", "")
    expr = re.sub(
        r"[a-zA-Z_][a-zA-Z_0-9$]*", lambda m: "(!" + q + ")" if m[0] == qn else m[0], expr
    )
    table = techlib.logic(expr, (*data, q))
    # Match the entire next-state function. An arbitrary second data pin must
    # never be silently tied off just because a cell resembles a scan flop.
    for order in itertools.permutations(data):
        d = order[0]
        en = order[1] if len(data) in (2, 4) else None
        scan, test = order[-2:] if len(data) >= 3 else (None, None)
        for dp, ep, sp in itertools.product((True, False), repeat=3):
            fn = d if dp else "!" + d
            if en:
                sel = en if ep else "!" + en
                fn = f"(({sel})&{fn})|(!({sel})&{q})"
            if scan:
                fn = f"(!{test}&({fn}))|({test}&{'!' if not sp else ''}{scan})"
            if table == techlib.logic(fn, (*data, q)):
                return StateCell(
                    **base,
                    kind=kind,
                    clock=clock,
                    clock_positive=pos,
                    d=d,
                    data_positive=dp,
                    enable=en,
                    enable_positive=ep,
                    scan=scan,
                    scan_positive=sp,
                    test=test,
                )
    raise ValueError("unsupported next-state truth table")


def _adapter(name, area, children):
    if set(children) != {"pin"}:
        return None
    pins = {p: a for p, a, _ in children["pin"]}
    args = sorted(p for p in pins if pins[p].get("direction") == "input")
    outs = [p for p in pins if pins[p].get("direction") == "output"]
    if (
        len(outs) != 1
        or len(pins) != len(args) + 1
        or not 1 <= len(args) <= 3
        or "three_state" in pins[outs[0]]
        or any(not _ID.fullmatch(p) for p in pins)
    ):
        return None
    fn = pins[outs[0]].get("function", "")
    for order in itertools.permutations(args):
        t = techlib.logic(fn, order)
        op = {
            (1, 1): "not",
            (2, 8): "and",
            (2, 14): "or",
            (2, 7): "nand",
            (2, 1): "nor",
            (3, 0xCA): "mux",
            (3, 0x35): "muxn",
        }.get((len(order), t))
        if op:
            return op, _Gate(name, area, order, outs[0])
    return None


def load(views):
    """Intersect per-corner state signatures and available adapter gates."""
    if not views:
        raise ValueError("expected at least one state library corner")
    skipped, common, gates = {}, None, None
    for corner, paths in views.items():
        if isinstance(paths, (str, Path)):
            paths = [paths]
        if not paths:
            raise ValueError("empty state library corner")
        local, helpers, seen = {}, {}, set()
        for path in paths:
            _, contents = _liberty(path)
            for name, attrs, children in contents.get("cell", ()):
                if name in seen:
                    raise ValueError(f"duplicate cell {name} in corner {corner}")
                seen.add(name)
                state = "clock_gating_integrated_cell" in attrs or {
                    "ff",
                    "latch",
                    "ff_bank",
                    "latch_bank",
                    "statetable",
                }.intersection(children)
                try:
                    _name(name)
                    area = float(attrs.get("area", "0"))
                    if not math.isfinite(area) or area <= 0:
                        raise ValueError("missing or invalid area")
                    if any(
                        _yes(attrs, k)
                        for k in (
                            "dont_use",
                            "is_isolation_cell",
                            "is_level_shifter",
                            "is_retention_cell",
                            "is_macro_cell",
                            "is_pad",
                        )
                    ):
                        raise ValueError("disabled or special-purpose cell")
                    if state:
                        local[name] = _parse_state(name, attrs, children, area)
                    else:
                        helper = _adapter(name, area, children)
                        if helper:
                            helpers[name] = helper
                except ValueError as exc:
                    if state:
                        skipped.setdefault(name, f"{corner}: {exc}")
        if common is None:
            common, gates = local, helpers
            continue
        for name in set(common) | set(local):
            if (
                name not in local
                or name not in common
                or replace(local[name], area=common[name].area) != common[name]
            ):
                skipped.setdefault(name, f"{corner}: absent or incompatible state signature")
                common.pop(name, None)
        for name, (op, gate) in list(gates.items()):
            if (
                name not in helpers
                or helpers[name][0] != op
                or replace(helpers[name][1], area=gate.area) != gate
            ):
                del gates[name]
    chosen = {}
    for op, gate in sorted(gates.values(), key=lambda x: (x[1].area, x[1].name)):
        chosen.setdefault(op, gate)
    return StateLibrary(dict(sorted(common.items())), skipped, chosen, tuple(views))


def decode(cell, pins):
    """Translate named physical pin connections to a logical state request."""
    if set(pins) - set(cell.inputs) - set(cell.outputs) or set(cell.inputs) - set(pins):
        raise ValueError("missing or unknown state pin")
    spec = dict(kind=cell.kind, clock_positive=cell.clock_positive)
    for k in ("clock", "d", "enable", "clear", "preset", "scan", "test", "q", "qn"):
        pin = getattr(cell, k)
        if pin and pins.get(pin):
            spec[k] = _signal(pins[pin], k in ("q", "qn"))
            if k in ("enable", "clear", "preset"):
                spec[k + "_positive"] = getattr(cell, k + "_positive")
    if not cell.data_positive:
        spec["data_positive"] = False
    if not cell.scan_positive:
        spec["scan_positive"] = False
    if cell.clear and cell.preset:
        if cell.conflict is None:
            raise ValueError("dual asynchronous controls have no complementary conflict state")
        spec["conflict"] = cell.conflict
    return _normalize(spec)


def _normalize(spec):
    spec = dict(spec)
    kind = spec.get("kind", "ff")
    spec["kind"] = kind
    gate = kind == "clock_gate"
    if kind not in ("ff", "latch", "clock_gate"):
        raise ValueError("unknown state kind")
    controls = ["clock", "enable"] + ([] if gate else ["reset", "clear", "preset"])
    signals = controls + ["test", "q"] + ([] if gate else ["d", "scan", "qn"])
    keys = set(signals + [k + "_positive" for k in controls] + ["kind"])
    if not gate:
        keys.update(("data_positive", "scan_positive", "reset_value", "reset_async", "conflict"))
    if set(spec) - keys:
        raise ValueError(f"unknown state setting {sorted(set(spec) - keys)}")
    if "clock" not in spec or not set(spec).intersection(("q", "qn")):
        raise ValueError("missing clock or output")
    if gate and "enable" not in spec or not gate and "d" not in spec:
        raise ValueError("missing data or gate enable")
    if not gate and ("scan" in spec) != ("test" in spec):
        raise ValueError("scan and test must be provided together")
    for k in signals:
        if k in spec:
            _signal(spec[k], k in ("q", "qn"))
    if spec.get("q") and spec.get("qn") == spec["q"]:
        raise ValueError("complementary outputs cannot share a signal")
    for k in controls:
        if k in spec:
            spec[k + "_positive"] = _flag(spec, k + "_positive")
        elif k + "_positive" in spec:
            raise ValueError("polarity without " + k)
    if gate:
        return spec
    spec["data_positive"] = _flag(spec, "data_positive")
    if "scan" in spec:
        spec["scan_positive"] = _flag(spec, "scan_positive")
    elif "scan_positive" in spec:
        raise ValueError("missing scan signal")
    for bit in ("reset_value", "conflict"):
        if bit in spec and (type(spec[bit]) is not int or spec[bit] not in (0, 1)):
            raise ValueError(bit + " must be 0 or 1")
    if "reset" in spec:
        if "preset" in spec or "clear" in spec:
            raise ValueError("reset and asynchronous control roles cannot be mixed")
        value = spec.pop("reset_value", 0)
        if _flag(spec, "reset_async"):
            spec.pop("reset_async", None)
            role = "preset" if value else "clear"
            spec[role] = spec.pop("reset")
            spec[role + "_positive"] = spec.pop("reset_positive")
        else:
            spec["reset_value"] = value
    elif "reset_value" in spec or "reset_async" in spec:
        raise ValueError("missing reset signal")
    if ("clear" in spec and "preset" in spec) != ("conflict" in spec):
        raise ValueError("conflict is required exactly for dual asynchronous controls")
    return spec


class _Circuit:
    def __init__(self, lib, name, prefix):
        self.lib, self.name = lib, _name(name)
        self.stem = _name(prefix + name + "_")
        self.pins, self.ops, self.lines = {}, [], []
        self.cost = 0.0
        self.residual = 0

    def gate(self, op, *args, out=None):
        # Decompose only when every primitive in the chosen cover is present.
        available = self.lib.gates.keys()
        if op not in available:
            if op == "mux":
                a, b, sel = args
                if "muxn" in available and "not" in available:
                    return self.gate("not", self.gate("muxn", a, b, sel), out=out)
                if "nand" in available:
                    left = self.gate("nand", a, self.invert(sel))
                    right = self.gate("nand", b, sel)
                    return self.gate("nand", left, right, out=out)
                if {"and", "or", "not"} <= available:
                    left = self.gate("and", a, self.invert(sel))
                    right = self.gate("and", b, sel)
                    return self.gate("or", left, right, out=out)
            if op == "not":
                for gate in ("nand", "nor"):
                    if gate in available:
                        return self.gate(gate, args[0], args[0], out=out)
            if op in ("and", "or") and "n" + op in available:
                return self.gate("not", self.gate("n" + op, *args), out=out)
        if out is None:
            out = self.stem + str(len(self.ops))
            self.lines.append(f"wire {out};")
        helper = self.lib.gates.get(op)
        if helper:
            pins = dict(zip(helper.args, args))
            pins[helper.output] = out
            self.cost += helper.area
            self.lines.append(_instance(helper.name, self.stem + "g" + str(len(self.ops)), pins))
        else:
            expr = {"not": "~{}", "mux": "{2} ? {1} : {0}", "and": "{} & {}", "or": "{} | {}"}[op]
            self.lines.append(f"assign {out} = {expr.format(*args)};")
            self.residual += 1
        self.ops.append(dict(op=op, args=list(args), out=out, cell=helper.name if helper else None))
        return out

    def invert(self, sig, flip=True):
        if not flip:
            return sig
        if sig in (_ZERO, _ONE):
            return _ONE if sig == _ZERO else _ZERO
        return self.gate("not", sig)


def _instance(cell, name, pins):
    return f"{cell} {name} (" + ", ".join(f".{k}({v})" for k, v in pins.items()) + ");"


def _compose(lib, cell, s, inv, name, prefix):
    c = _Circuit(lib, name, prefix)
    pins = c.pins

    def control(role, positive=True):
        return c.invert(s[role], s[role + "_positive"] != positive)

    if cell.kind == "clock_gate":
        if s["clock_positive"] != cell.clock_positive:
            return None
        pins[cell.clock] = s["clock"]
        enable = control("enable")
        if cell.test:
            pins[cell.test] = s.get("test", _ZERO)
        elif "test" in s:
            enable = c.gate("or", enable, s["test"])
        pins[cell.enable] = enable
        pins[cell.q] = s["q"]
    else:
        if "conflict" in s and cell.conflict != (s["conflict"] ^ inv):
            return None
        for role, alternate in (("clear", "preset"), ("preset", "clear")):
            pin = getattr(cell, role)
            src = alternate if inv else role
            pos = getattr(cell, role + "_positive")
            if src in s:
                if not pin:
                    return None
                pins[pin] = control(src, pos)
            elif pin:
                pins[pin] = _ZERO if pos else _ONE
        # Expose both logical phases only if needed for the interface or feedback.
        positive, negative = (cell.qn, cell.q) if inv else (cell.q, cell.qn)
        use_scan = bool(cell.scan and "scan" in s and "reset" not in s)
        native_en = bool(cell.enable and "reset" not in s and ("scan" not in s or use_scan))
        feedback = "enable" in s and not native_en and cell.kind == "ff"
        outputs = {"q": positive, "qn": negative}
        for role, pin in outputs.items():
            if pin and role in s:
                pins[pin] = s[role]
        if not any(p in pins for p in cell.outputs):
            pin = positive or negative
            pins[pin] = c.stem + "state"
            c.lines.append("wire " + pins[pin] + ";")
        q = None
        for role, pin in outputs.items():
            if role not in s and not (role == "q" and feedback):
                continue
            if pin in pins:
                signal = pins[pin]
            else:
                src = next(pins[p] for p in cell.outputs if p in pins)
                signal = c.gate("not", src, out=s.get(role))
            if role == "q":
                q = signal
        data = c.invert(s["d"], not s["data_positive"])
        clock = control("clock", cell.clock_positive)
        if "enable" in s:
            if native_en:
                pins[cell.enable] = control("enable", cell.enable_positive)
            elif cell.kind == "latch":
                active = control("enable")
                for k in ("reset", "test"):
                    if k in s:
                        active = c.gate("or", active, control(k) if k == "reset" else s[k])
                clock = c.gate(
                    "and" if cell.clock_positive else "or",
                    clock,
                    c.invert(active, not cell.clock_positive),
                )
            else:
                data = c.gate("mux", q, data, control("enable"))
        if cell.enable and cell.enable not in pins:
            pins[cell.enable] = _ONE if cell.enable_positive else _ZERO
        if "scan" in s and not use_scan:
            data = c.gate("mux", data, control("scan"), s["test"])
        if cell.scan:
            pins[cell.scan] = control("scan", cell.scan_positive ^ inv) if use_scan else _ZERO
            pins[cell.test] = s["test"] if use_scan else _ZERO
        if "reset" in s:
            data = c.gate("mux", data, _ONE if s["reset_value"] else _ZERO, control("reset"))
        pins[cell.d] = c.invert(data, inv == cell.data_positive)
        pins[cell.clock] = clock

    c.lines.append(_instance(cell.name, name, pins))
    return dict(
        cell=cell.name,
        area_um2=cell.area + c.cost,
        state_area_um2=cell.area,
        pins=pins,
        adapters=c.ops,
        unmapped_adapters=c.residual,
        inverted=inv,
        verilog="\n".join(c.lines) + "\n",
        name=name,
        prefix=prefix,
    )


def _rank(result):
    return (
        result["unmapped_adapters"],
        len(result["adapters"]),
        result["area_um2"],
        len(result["pins"]),
        result["cell"],
        result["inverted"],
    )


def bind(lib, spec, *, name="u_state", prefix="ls_"):
    """Return a checked structural implementation, independent of cell names."""
    s = _normalize(spec)
    stem = _name(prefix + name + "_")
    if any(isinstance(v, str) and v.startswith(stem) for v in s.values()):
        raise ValueError("state instance prefix collides with a signal")
    # The same semantic shape can occur millions of times. Cache only the
    # winning implementation, never the names of user signals or instances.
    key = tuple(
        sorted(
            (k, v if k == "kind" or not isinstance(v, str) or v in (_ZERO, _ONE) else "*")
            for k, v in s.items()
        )
    )
    if key in lib._plans:
        cell, phase = lib._plans[key]
        return _compose(lib, cell, s, phase, name, prefix)
    options = []
    for cell in lib.cells.values():
        if cell.kind != s["kind"]:
            continue
        for phase in ([False] if cell.kind == "clock_gate" else [False, True]):
            result = _compose(lib, cell, s, phase, name, prefix)
            if result:
                options.append(result)
    if not options:
        raise ValueError(f"no compatible {s['kind']} cell for clock and asynchronous controls")
    result = min(options, key=_rank)
    verify(lib, s, result)
    lib._plans[key] = lib.cells[result["cell"]], result["inverted"]
    return result


def rebind(src_lib, dst_lib, cell, pins, *, name="u_state", prefix="ls_"):
    if isinstance(cell, str):
        if cell not in src_lib.cells:
            raise ValueError(f"{cell}: {src_lib.skipped.get(cell, 'unknown state cell')}")
        cell = src_lib.cells[cell]
    return bind(dst_lib, decode(cell, pins), name=name, prefix=prefix)


def verify(lib, spec, result):
    """Exhaustively check the selected circuit's two-state transition relation."""
    s = _normalize(spec)
    cell = lib.cells.get(result.get("cell"))
    if not cell or cell.kind != s["kind"]:
        raise ValueError("unexpected state cell")
    inv = result["inverted"]
    expected = _compose(lib, cell, s, inv, result["name"], result["prefix"])
    if expected != result:
        raise ValueError("state binding diverges from structural netlist")
    pins = result["pins"]
    roles = ("clock", "enable", "clear", "preset", "reset", "d", "scan", "test")
    inputs = sorted({s[k] for k in roles if k in s} - {_ZERO, _ONE})
    for pattern in itertools.product((False, True), repeat=len(inputs) + 1):
        old = pattern[-1]
        env = dict(zip(inputs, pattern))
        env[_ZERO], env[_ONE] = False, True
        physical = old ^ inv
        for pin, val in ((cell.q, physical), (cell.qn, not physical)):
            if pin in pins and cell.kind != "clock_gate":
                env[pins[pin]] = val
        for op in result["adapters"]:
            vals = [env[x] for x in op["args"]]
            if op["op"] == "not":
                val = not vals[0]
            elif op["op"] in ("mux", "muxn"):
                val = (vals[1] if vals[2] else vals[0]) ^ (op["op"] == "muxn")
            else:
                val = (all if op["op"] in ("and", "nand") else any)(vals) ^ op["op"].startswith("n")
            env[op["out"]] = val

        def source(key):
            return key in s and env[s[key]] == s.get(key + "_positive", True)

        def target(key):
            pin = getattr(cell, key)
            return pin is not None and env[pins[pin]] == getattr(cell, key + "_positive", True)

        if cell.kind == "clock_gate":
            match = source("clock") == target("clock") and (source("enable") or source("test")) == (
                target("enable") or target("test")
            )
        else:
            wanted = env[s["d"]] == s["data_positive"]
            if "enable" in s and not source("enable"):
                wanted = old
            if source("test"):
                wanted = source("scan")
            if source("reset"):
                wanted = bool(s["reset_value"])
            if not source("clock"):
                wanted = old
            if source("clear") or source("preset"):
                wanted = (
                    bool(s["conflict"])
                    if source("clear") and source("preset")
                    else source("preset")
                )
            found = env[pins[cell.d]] == cell.data_positive
            if cell.enable and not target("enable"):
                found = physical
            if target("test"):
                found = target("scan")
            if not target("clock"):
                found = physical
            if target("clear") or target("preset"):
                found = (
                    bool(cell.conflict)
                    if target("clear") and target("preset")
                    else target("preset")
                )
            match = wanted == (found ^ inv) and all(
                env[s[k]] == value for k, value in (("q", old), ("qn", not old)) if k in s
            )
        if not match:
            raise ValueError("state transition mismatch")
    return True
