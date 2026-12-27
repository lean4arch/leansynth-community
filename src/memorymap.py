"""SRAM contracts and lossless structural tiling, independent of macro names."""

from __future__ import annotations

from dataclasses import dataclass, asdict
import itertools
import json
import math
import re
from pathlib import Path

from statecells import _name, _signal, _flag, _instance, _ZERO, _ONE, _liberty, _literal


@dataclass(frozen=True)
class Macro:
    name: str
    depth: int
    width: int
    area_um2: float
    ports: tuple[dict, ...]
    latency: int
    collision: str
    bit_order: str
    disabled: str = "hold"
    addr_order: str = "lsb0"


def _int(value, field, minimum=1, maximum=2**31):
    if type(value) is not int or not minimum <= value <= maximum:
        raise ValueError(f"invalid {field}")
    return value


def _ceil(n, d):
    return (n + d - 1) // d


def _aw(depth):
    return max(1, (depth - 1).bit_length())


def _port(port, width, physical, latency):
    if not isinstance(port, dict) or port.get("kind") not in ("r", "w", "rw"):
        raise ValueError("expected memory port kind r, w or rw")
    p = dict(port)
    kind = p["kind"]
    required = ["addr"]
    if "w" in kind or latency:
        required.append("clock")
    if "r" in kind:
        required.append("dout")
    if "w" in kind:
        required.append("din")
    if kind == "rw":
        required.append("write")
    if set(required) - set(p):
        raise ValueError(f"missing {kind} memory pins {sorted(set(required) - set(p))}")
    fields = set(required + ["kind"])
    if "enable" in p:
        fields.add("enable")
    if "w" in kind and "mask" in p:
        fields.update(("mask", "mask_granularity"))
        if width % _int(p.get("mask_granularity"), "mask granularity"):
            raise ValueError("mask granularity must divide the data width")
    for pin in list(fields - {"kind", "mask_granularity"}):
        if pin in ("clock", "enable", "write", "mask"):
            key = pin + "_positive"
            p[key] = _flag(p, key)
            fields.add(key)
        if physical or pin not in ("clock", "enable", "write"):
            _name(p[pin])
        else:
            _signal(p[pin])
    if set(p) - fields:
        raise ValueError(f"unsupported {kind} port fields {sorted(set(p) - fields)}")
    return p


def _contract(data, physical):
    if not isinstance(data, dict):
        raise ValueError("expected a memory contract")
    keys = {
        "width",
        "depth",
        "ports",
        "latency",
        "collision",
        "bit_order",
        "disabled",
        "addr_order",
    }
    if physical:
        keys.update(("name", "area_um2"))
    if set(data) - keys:
        raise ValueError(f"unsupported memory fields {sorted(set(data) - keys)}")
    width = _int(data.get("width"), "memory width", maximum=1048576)
    depth = _int(data.get("depth"), "memory depth")
    latency = _int(data.get("latency"), "read latency", minimum=0)
    if data.get("collision") not in ("old", "new", "hold", "undefined"):
        raise ValueError("specify old, new, hold or undefined collision behavior")
    if data.get("bit_order", "lsb0") not in ("lsb0", "msb0") or data.get(
        "addr_order", "lsb0"
    ) not in ("lsb0", "msb0"):
        raise ValueError("invalid memory bit order")
    disabled = data.get("disabled", "hold" if latency else "undefined")
    if disabled not in ("hold", "undefined") or (not latency and disabled != "undefined"):
        raise ValueError("unsupported disabled read behavior")
    if not latency and data["collision"] == "hold":
        raise ValueError("asynchronous reads cannot retain a prior read on collision")
    if not isinstance(data.get("ports"), (list, tuple)) or not 1 <= len(data["ports"]) <= 6:
        raise ValueError("expected one to six memory ports")
    ports = tuple(_port(p, width, physical, latency) for p in data["ports"])
    if not any("r" in p["kind"] for p in ports) or not any("w" in p["kind"] for p in ports):
        raise ValueError("SRAM needs both read and write access")
    pins = {}
    for p in ports:
        for k in ("addr", "clock", "enable", "write", "din", "dout", "mask"):
            if k not in p:
                continue
            v = p[k]
            role = (
                "output" if k == "dout" else "input",
                {
                    "addr": _aw(depth),
                    "din": width,
                    "dout": width,
                    "mask": width // p.get("mask_granularity", 1),
                }.get(k, 1),
            )
            if v in pins and (pins[v] != role or k == "dout"):
                raise ValueError("conflicting memory pin directions or widths")
            pins[v] = role
    if any(p.get("clock") in (_ZERO, _ONE) for p in ports):
        raise ValueError("SRAM clocks must be variable signals")
    area = data.get("area_um2") if physical else 0
    if type(area) not in (int, float) or not math.isfinite(area) or (physical and area <= 0):
        raise ValueError("macro area_um2 must be finite and positive")
    return Macro(
        _name(data.get("name")) if physical else "request",
        depth,
        width,
        float(area),
        ports,
        latency,
        data["collision"],
        data.get("bit_order", "lsb0"),
        disabled,
        data.get("addr_order", "lsb0"),
    )


def _from_liberty(path):
    """Accept complete memory groups, never infer protocol from pin names."""
    _, groups = _liberty(path)
    types = {n: a for n, a, _ in groups.get("type", ())}
    found = []
    for name, attrs, children in groups.get("cell", ()):
        if not children.get("memory") or attrs.get("dont_use", "").lower() in ("true", "1"):
            continue
        if len(children["memory"]) != 1:
            raise ValueError(f"{name}: ambiguous memory groups")
        _, meta, _ = children["memory"][0]
        if meta.get("type", "").lower() != "ram":
            raise ValueError(f"{name}: expected RAM metadata")
        # Liberty alone often omits latency and read-during-write semantics.
        if any(
            k not in meta
            for k in ("address_width", "word_width", "latency", "collision", "bit_order")
        ):
            raise ValueError(f"{name}: incomplete SRAM metadata, supply an explicit JSON contract")
        if set(meta) - {
            "type",
            "address_width",
            "word_width",
            "latency",
            "collision",
            "bit_order",
            "disabled",
            "addr_order",
        }:
            raise ValueError(f"{name}: unsupported SRAM metadata, supply an explicit JSON contract")
        aw = _int(int(meta["address_width"]), "address width", maximum=31)
        width = int(meta["word_width"])
        ports = {}
        pins = {}
        for pin, info, sub in children.get("pin", []) + children.get("bus", []):
            if pin in pins:
                raise ValueError("duplicate memory pin")
            bits = int(types.get(info.get("bus_type"), {}).get("bit_width", "1"))
            pins[pin] = (info.get("direction"), bits)
            for group, data_pin in (("memory_read", "dout"), ("memory_write", "din")):
                for _, a, _ in sub.get(group, ()):
                    if set(a) - {
                        "address",
                        "clocked_on",
                        "enable",
                        "write",
                        "mask",
                        "mask_granularity",
                        "port",
                    }:
                        raise ValueError(f"{name}: unsupported memory port metadata")
                    addr = _name(a.get("address"))
                    key = a.get("port", addr)
                    p = ports.setdefault(key, dict(addr=addr))
                    if p["addr"] != addr or data_pin in p:
                        raise ValueError("ambiguous memory access")
                    p[data_pin] = pin
                    for src, dest in (
                        ("clocked_on", "clock"),
                        ("enable", "enable"),
                        ("write", "write"),
                        ("mask", "mask"),
                    ):
                        if src in a:
                            names = tuple(
                                sorted(set(re.findall(r"[a-zA-Z_][a-zA-Z_0-9$]*", a[src])))
                            )
                            if len(names) != 1:
                                raise ValueError(
                                    "complex memory controls require an explicit contract"
                                )
                            ctl = _literal(a[src], names)
                            for k, v in ((dest, ctl[0]), (dest + "_positive", ctl[1])):
                                if p.setdefault(k, v) != v:
                                    raise ValueError(
                                        "different port controls require an explicit contract"
                                    )
                    if "mask_granularity" in a:
                        p["mask_granularity"] = int(a["mask_granularity"])
        used = {}
        for p in ports.values():
            p["kind"] = ("r" if "dout" in p else "") + ("w" if "din" in p else "")
            for k in ("addr", "clock", "enable", "write", "din", "dout", "mask"):
                if k in p:
                    bits = {
                        "addr": aw,
                        "din": width,
                        "dout": width,
                        "mask": width // _int(p.get("mask_granularity", 1), "mask granularity"),
                    }.get(k, 1)
                    used[p[k]] = ("output" if k == "dout" else "input", bits)
        if used != pins:
            raise ValueError(f"{name}: inconsistent memory pin roles or bus widths")
        found.append(
            _contract(
                dict(
                    name=name,
                    area_um2=float(attrs.get("area", 0)),
                    depth=1 << aw,
                    width=width,
                    ports=list(ports.values()),
                    latency=int(meta["latency"]),
                    collision=meta["collision"],
                    bit_order=meta["bit_order"],
                    **{k: meta[k] for k in ("disabled", "addr_order") if k in meta},
                ),
                True,
            )
        )
    if not found:
        raise ValueError("no usable memory group, supply an explicit JSON contract")
    return found


def load(paths):
    """Load one or more physical SRAM contracts from local files."""
    if isinstance(paths, (str, Path)):
        paths = [paths]
    result = []
    for entry in paths:
        path = Path(entry)
        if path.name.lower().endswith((".lib", ".lib.gz")):
            result.extend(_from_liberty(path))
        elif path.suffix.lower() == ".json":
            data = json.loads(path.read_bytes())
            if isinstance(data, dict) and set(data) == {"macros"}:
                data = data["macros"]
            if isinstance(data, dict):
                data = [data]
            if not isinstance(data, list) or not data:
                raise ValueError("empty or invalid SRAM catalog")
            result.extend(_contract(m, True) for m in data)
        else:
            raise ValueError("use .json, .lib or .lib.gz for memory contracts")
    if len(set(m.name for m in result)) != len(result):
        raise ValueError("duplicate SRAM macro name")
    return result


def decode(macro, pins):
    """Recover a logical SRAM request from a complete named-pin instance."""
    doc = asdict(macro)
    doc.pop("area_um2")
    doc.pop("name")
    used = set()
    for port in doc["ports"]:
        for key in ("clock", "enable", "addr", "write", "din", "dout", "mask"):
            if key in port:
                used.add(port[key])
                port[key] = pins.get(port[key])
    if used != set(pins):
        raise ValueError("missing or unexpected SRAM pin")
    _contract(doc, False)
    return doc


def _invert(s):
    if s in (_ZERO, _ONE):
        return _ONE if s == _ZERO else _ZERO
    if s.startswith("~(") and s.endswith(")") and s.count("(") == 1:
        return s[2:-1]
    return f"~({s})"


def _active(p, key):
    if key not in p:
        return _ONE
    return p[key] if p[key + "_positive"] else _invert(p[key])


def _bits(bus, width, order):
    """Signals in increasing order of logical significance."""
    if width == 1:
        return [bus]
    return [f"{bus}[{i}]" for i in (range(width) if order == "lsb0" else reversed(range(width)))]


def _concat(low_first, order="lsb0"):
    if len(low_first) == 1:
        return low_first[0]
    seq = reversed(low_first) if order == "lsb0" else low_first
    return "{" + ", ".join(seq) + "}"


def _plan(req, m, order):
    if (req.latency, req.collision, req.disabled) != (m.latency, m.collision, m.disabled):
        raise ValueError("latency, collision or disabled-read behavior mismatch")
    banks, lanes = _ceil(req.depth, m.depth), _ceil(req.width, m.width)
    if banks * lanes > 65536:
        raise ValueError("SRAM tiling exceeds 65536 instances")
    if banks > 1 and req.collision == "hold" and req.disabled != "hold":
        raise ValueError("unselected banks must retain their output during a hold collision")
    if banks > 1 and (req.latency > 1 or req.collision == "hold" and len(req.ports) > 1):
        raise ValueError("unsupported bank selection across pipelined reads or hold collisions")
    # Preserve the order of all writers in case of simultaneous writes.
    writes = [j for j in order if "w" in m.ports[j]["kind"]]
    if writes != sorted(writes):
        raise ValueError("ambiguous write priority")
    for i, j in enumerate(order):
        src, dst = req.ports[i], m.ports[j]
        if src["kind"] != dst["kind"]:
            raise ValueError("different memory port roles")
        if ("enable" in src or banks > 1) and "enable" not in dst:
            raise ValueError("physical port lacks chip enable")
        if "mask" in src:
            if "mask" not in dst or src["mask_granularity"] % dst["mask_granularity"]:
                raise ValueError("physical write mask cannot represent all logical write groups")
    return banks, lanes


def _render(req, m, order, name):
    banks, lanes = _plan(req, m, order)
    stem = "ls_" + _name(name) + "_"
    lines, instances, decoders = [], [], {}
    if any(v.startswith(stem) for p in req.ports for v in p.values() if isinstance(v, str)):
        raise ValueError("memory instance prefix collides with a signal")
    # Compute quotient and remainder using the actual macro depth. A power of
    # two allows simple slices. Non-power-of-two geometries retain all rows.
    for i, src in enumerate(req.ports):
        addr = src["addr"]
        aw = _aw(req.depth)
        if req.addr_order == "msb0" and aw > 1:
            addr = _concat(_bits(addr, aw, req.addr_order))
        local = addr
        if banks > 1 or aw != _aw(m.depth) or m.addr_order != "lsb0":
            key = src["addr"]
            if key not in decoders:
                local = stem + f"a{i}"
                expr = f"({addr} % {m.depth})" if banks > 1 else addr
                lines.append(f"wire [{_aw(m.depth)-1}:0] {local} = {expr};")
                if m.addr_order == "msb0":
                    local = _concat(_bits(local, _aw(m.depth), "msb0"))
                decoders[key] = local
            local = decoders[key]
        decoders[i] = (local, addr)
    reads = {(i, b): [] for i, p in enumerate(req.ports) if "dout" in p for b in range(banks)}
    selectors = {}
    for i, p in enumerate(req.ports):
        if banks == 1 or "dout" not in p:
            continue
        select = f"({decoders[i][1]} / {m.depth})"
        if req.latency:
            reg = stem + f"sel{i}"
            event = "posedge" if p["clock_positive"] else "negedge"
            read = _active(p, "enable")
            if "write" in p and req.collision in ("hold", "undefined"):
                read += " & " + _invert(_active(p, "write"))
            lines.append(f"reg [{_aw(banks)-1}:0] {reg};")
            lines.append(f"always @({event} {p['clock']}) if ({read}) {reg} <= {select};")
            select = reg
        selectors[i] = select
    for bank in range(banks):
        for lane in range(lanes):
            offset = lane * m.width
            count = min(m.width, req.width - offset)
            pins = {}

            def connect(pin, net):
                if pins.setdefault(pin, net) != net:
                    raise ValueError("shared macro pin has incompatible connections")

            for i, j in enumerate(order):
                src, dst = req.ports[i], m.ports[j]
                local, addr = decoders[i]
                connect(dst["addr"], local)
                for key in ("enable", "clock", "write"):
                    if key in dst:
                        sig = _active(src, key)
                        if key == "enable" and banks > 1:
                            sig = f"({sig} & (({addr} / {m.depth}) == {bank}))"
                        connect(dst[key], sig if dst[key + "_positive"] else _invert(sig))
                direct = req.width == m.width and req.bit_order == m.bit_order
                if "din" in src:
                    data = src["din"]
                    if not direct:
                        data = _bits(data, req.width, req.bit_order)[offset : offset + count]
                        data = _concat(data + [_ZERO] * (m.width - count), m.bit_order)
                    connect(dst["din"], data)
                if "mask" in dst:
                    mask = []
                    if "mask" in src:
                        gran = src["mask_granularity"]
                        source = _bits(src["mask"], req.width // gran, req.bit_order)
                    for bit in range(0, m.width, dst["mask_granularity"]):
                        value = _ZERO if bit >= count else _ONE
                        if bit < count and "mask" in src:
                            value = source[(offset + bit) // gran]
                            if not src["mask_positive"]:
                                value = _invert(value)
                        mask.append(value if dst["mask_positive"] else _invert(value))
                    connect(dst["mask"], _concat(mask, m.bit_order))
                if "dout" in src:
                    if direct and banks == 1:
                        connect(dst["dout"], src["dout"])
                    else:
                        wire = stem + f"q{i}_b{bank}_l{lane}"
                        lines.append(f"wire [{m.width-1}:0] {wire};")
                        connect(dst["dout"], wire)
                        reads[i, bank].extend(_bits(wire, m.width, m.bit_order)[:count])
            instance = name if banks * lanes == 1 else f"{name}_b{bank}_l{lane}"
            lines.append(_instance(m.name, instance, pins))
            instances.append(dict(name=instance, bank=bank, lane=lane, pins=pins))
    for i, p in enumerate(req.ports):
        if "dout" not in p or not reads[i, 0]:
            continue
        expr = _concat(reads[i, banks - 1], req.bit_order)
        for bank in reversed(range(banks - 1)):
            expr = (
                f"({selectors[i]} == {bank}) ? {_concat(reads[i, bank], req.bit_order)} : " + expr
            )
        lines.append("assign " + p["dout"] + " = " + expr + ";")
    return dict(
        cell=m.name,
        count=banks * lanes,
        area_um2=m.area_um2 * banks * lanes,
        banks=banks,
        lanes=lanes,
        order=list(order),
        name=name,
        instances=instances,
        select_register_bits=(len(selectors) * _aw(banks) if req.latency else 0),
        verilog="\n".join(lines) + "\n",
    )


def _orders(req, m):
    if len(req.ports) != len(m.ports):
        return
    for order in itertools.permutations(range(len(m.ports))):
        if all(a["kind"] == m.ports[b]["kind"] for a, b in zip(req.ports, order)):
            yield order


def bind(macros, spec, *, name="u_mem"):
    """Bind one complete request, minimizing total macro area then tile count."""
    req = _contract(spec, False)
    macros = list(macros)
    options, failures = [], []
    for m in macros:
        failure = "port count or role mismatch"
        for order in _orders(req, m):
            try:
                options.append(_render(req, m, order, name))
                break
            except ValueError as exc:
                failure = str(exc)
        else:
            failures.append(f"{m.name}: {failure}")
    if not options:
        raise ValueError("no compatible SRAM macro: " + ", ".join(failures[:6]))
    chosen = min(options, key=lambda r: (r["area_um2"], r["count"], r["banks"], r["cell"]))
    verify(macros, spec, chosen)
    return chosen


def verify(macros, spec, result):
    """Check pin wiring, protocol compatibility and coverage of every valid bit."""
    req = _contract(spec, False)
    target = [m for m in macros if m.name == result.get("cell")]
    if len(target) != 1:
        raise ValueError("missing or ambiguous macro")
    m = target[0]
    order = result.get("order")
    if (
        not isinstance(order, list)
        or sorted(order) != list(range(len(req.ports)))
        or len(order) != len(m.ports)
    ):
        raise ValueError("invalid SRAM port assignment")
    if _render(req, m, order, result["name"]) != result:
        raise ValueError("SRAM implementation differs from the required wiring")
    seen = {(p["bank"], p["lane"]) for p in result["instances"]}
    last_bank, last_lane = (req.depth - 1) // m.depth, (req.width - 1) // m.width
    if seen != set(itertools.product(range(last_bank + 1), range(last_lane + 1))):
        raise ValueError("incomplete SRAM coverage")
    # Each physical mask must affect exactly one logical group (or only padding).
    for i, j in enumerate(order):
        a, b = req.ports[i], m.ports[j]
        if "mask" not in a:
            continue
        for lane in range(last_lane + 1):
            for k in range(0, m.width, b["mask_granularity"]):
                begin = lane * m.width + k
                end = min(req.width, begin + b["mask_granularity"])
                if (
                    begin < end
                    and begin // a["mask_granularity"] != (end - 1) // a["mask_granularity"]
                ):
                    raise ValueError("mask spans multiple logical write groups")
    return True
