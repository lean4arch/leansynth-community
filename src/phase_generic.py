"""Technology-parametric adapter for the dual-phase waveform mapper.

The native optimizer uses sampled arc envelopes solely for candidate generation.
Always score the exported implementation with the common full-table evaluator.
"""

from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

import techlib

BIN = Path(__file__).resolve().parent / "bin" / ("phase_generic.exe" if os.name == "nt" else "phase_generic")
MAX_CAP = 2**31 - 1


def _positive(values, default):
    return median([x for x in values if 0 < x < techlib.LIMIT] or [default])


def _sample(axis, count, low, high):
    """Choose sample positions in physical units before quantization."""
    values = sorted(x for x in axis if x > 0)
    if values:
        a = min(low, values[len(values) // 20])
        b = max(high, values[len(values) * 19 // 20])
    else:
        a, b = low, high
    return tuple(a * (b / a) ** (i / (count - 1)) for i in range(count))


def _limits(samples, scale):
    return [min(MAX_CAP, round((x + y) * scale / 2)) for x, y in zip(samples, samples[1:])]


def _interpolate(table, xs, ys, pairs):
    # Arc tables in the same library often share axes. Compute brackets once.
    def samples(axis, grid):
        key = axis, grid
        if key not in pairs:
            q = []
            for v in grid:
                if len(axis) == 1:
                    q.append((0, 0, 0.))
                else:
                    i = min(max(0, bisect_right(axis, v) - 1), len(axis) - 2)
                    q.append((i, i + 1, (v - axis[i]) / (axis[i + 1] - axis[i])))
            pairs[key] = q
        return pairs[key]

    z, width = table.z, len(table.y)
    cols = samples(table.y, ys)
    for x, y, u in samples(table.x, xs):
        a, b = x * width, y * width
        for i, j, v in cols:
            lo = z[a + i] + (z[a + j] - z[a + i]) * v
            hi = z[b + i] + (z[b + j] - z[b + i]) * v
            yield lo + (hi - lo) * u


def _arc_key(arc):
    return (arc.sense, *((t.x, t.y, t.z)
                         for t in (arc.rise, arc.fall, arc.rise_slew, arc.fall_slew)))


def _canonical(cell, corners):
    """Order pins by function and electrical properties, never by a drive suffix."""
    n = len(cell.inputs)
    truth, = cell.outputs.values()

    def pin(i):
        p = cell.inputs[i]
        weight = sum((truth >> row) & 1 for row in range(1 << n) if (row >> i) & 1)
        return weight, tuple((cell.views[c].caps[p], tuple(
            _arc_key(a)
            for a in cell.views[c].arcs if a.src == p)) for c in corners)

    order = sorted(range(n), key=pin)
    value = 0
    for row in range(1 << n):
        src = sum(((row >> j) & 1) << p for j, p in enumerate(order))
        value |= ((truth >> src) & 1) << row
    return value, tuple(cell.inputs[p] for p in order)


@dataclass(frozen=True)
class Catalog:
    cells: tuple
    records: bytes
    maxloads: bytes
    time_scale: float
    cap_scale: float


def _catalog(tech):
    # The single-root phase kernel competes with the general multi-output mapper.
    # Never pretend two outputs of one physical cell are independent gates.
    groups = defaultdict(list)
    for cell in techlib.native_cells(tech):
        if len(cell.outputs) != 1:
            continue
        output, = cell.outputs
        if any({a.src for a in v.arcs} != set(cell.inputs) for v in cell.views.values()):
            continue
        truth, pins = _canonical(cell, tech.corners)
        limit = min(v.max_cap[output] for v in cell.views.values())
        key = (cell.area, -limit, tuple(tuple(cell.views[c].caps[p] for p in pins)
                                       for c in tech.corners))
        # Resolve equal physical area and capacitance by the actual timing
        # tables, independent of the input library's cell name ordering.
        key += (tuple((cell.views[c].max_slew[output], cell.views[c].max_fanout[output],
                       tuple(tuple(_arc_key(a) for a in cell.views[c].arcs if a.src == p)
                             for p in pins)) for c in tech.corners),)
        groups[len(pins), truth].append((key, cell, pins, output, limit, truth))
    if (1, 1) not in groups:
        return None

    # Slot zero is the inverter in the native protocol. Its actual name and pin
    # order are discovered from the library's truth table. Retain several drives
    # per function to bound the signed-cut cross product on large libraries.
    selected = [min(groups[1, 1], key=lambda x: x[0])]
    for (arity, _), members in sorted(groups.items()):
        if arity < 2:
            continue
        ranked = sorted(members, key=lambda x: x[0])
        n = len(ranked)
        if n > 4:
            ranked = [ranked[j] for j in (0, 1, n // 2, n - 1)]
        selected.extend(ranked)

    views = [v for _, cell, *_ in selected for v in cell.views.values()]
    caps = [x for v in views for x in v.caps.values() if x > 0]
    arcs = [a for v in views for a in v.arcs]
    xs = [x for a in arcs for x in a.rise.x if x > 0]
    ys = [y for a in arcs for y in a.rise.y if y > 0]
    physical = _positive(caps, _positive(ys, 1.) / 4)
    ref = _positive((t for a in arcs for t in (a.rise.z[len(a.rise.z) // 2],
                                               a.fall.z[len(a.fall.z) // 2])), _positive(xs, 1.))
    slew = _sample(xs, 5, ref / 3, ref * 3)
    load = _sample(ys, 6, physical / 2, physical * 16)
    area_scale = 4096 / min(rec[1].area for rec in selected)
    time_scale, cap_scale = 256 / ref, 4096 / physical

    def tbin(x):
        return max(1, min(10000000, round(x * time_scale)))

    def cbin(x):
        return min(MAX_CAP, max(1, round(x * cap_scale)))

    taps = sorted(caps or [physical])
    low = min(physical * .75, taps[len(taps) // 4])
    high = max(physical * 1.75, taps[3 * len(taps) // 4])
    prefix = [len(tech.corners), cbin(physical), cbin(low), cbin(high), tbin(4 * ref),
              *_limits(load, cap_scale), *_limits(slew, time_scale)]
    rows = [" ".join(map(str, prefix))]
    cells, limits, pairs = [], [], {}
    for _, cell, pins, out, limit, truth in selected:
        record = [len(pins), min(MAX_CAP, max(1, round(cell.area * area_scale))), truth]
        for corner in tech.corners:
            v = cell.views[corner]
            for pin in pins:
                record.append(cbin(v.caps[pin]))
                timing = [a for a in v.arcs if a.src == pin]
                for kind in (("rise", "fall"), ("rise_slew", "fall_slew")):
                    tables = [_interpolate(getattr(a, edge), slew, load, pairs)
                              for a in timing for edge in kind]
                    record.extend(tbin(max(z)) for z in zip(*tables))
        rows.append(" ".join(map(str, record)))
        cells.append((cell.name, pins, out))
        limits.append(str(cbin(limit)))
    return Catalog(tuple(cells), ("\n".join(rows) + "\n").encode("ascii"),
                   (" ".join(limits) + "\n").encode("ascii"), time_scale, cap_scale)


@lru_cache(4)
def _memo(tech):
    return _catalog(tech.value)


class _Snapshot:
    """One immutable loaded technology per process, scoped to its own snapshot."""
    def __init__(self, value):
        self.value = value

    def __eq__(self, other):
        return self.value is other.value

    def __hash__(self):
        return id(self.value)


def _render(header, inputs, ports, catalog, data):
    prefix = "ls_"
    while any(prefix in line for line in header):
        prefix += "x"
    names = {0: "1'b0", 1: "1'b1"}
    names.update((2 * i, name) for i, name in enumerate(inputs, 1))
    wires, gates = [], []
    for line in data.splitlines():
        root, index, *args = map(int, line.split())
        kind, pins, out = catalog.cells[index]
        if root in names or len(args) != len(pins):
            raise ValueError("invalid native mapped instance")
        nets = [f".{p}({names[a]})" for p, a in zip(pins, args)]
        name = names[root] = prefix + "n" + str(root)
        wires.append(f"wire {name};")
        nets.append(f".{out}({name})")
        gates.append(f"{kind} {prefix}g{root} (" + ", ".join(nets) + ");")
    assignments = [f"assign {p} = {names[int(v)]};" for p, v in ports]
    return "\n".join([*header, *wires, *gates, *assignments, "endmodule", ""])


def map_phase(image: Path, tech: techlib.Technology, constraints: dict,
              output: Path, mode: int = 0) -> bool:
    """Map a techmap._image AND DAG with one common, library-derived model.

    Mode 0 uses the user deadline. Modes 1 and 2 probe the low-delay and
    low-area endpoints. False means the library cannot cover this graph.
    Other errors are reported rather than silently accepting a failed check.
    Set constraints["effort"] to "bounded" to cap matched choices, waveform
    labels and recovery sweeps, or "full" for the unbounded pin match list and
    three successive load/refcount updates. Default effort scales with DAG size.
    """
    catalog = _memo(_Snapshot(tech))
    if catalog is None:
        return False
    with Path(image).open(encoding="ascii") as f:
        ni, no, ng, nh = map(int, next(f).split())
        header = [next(f).rstrip() for _ in range(nh)]
        inputs = next(f).split()
        ports = [next(f).split() for _ in range(no)]
        dag = f.read()
    if len(inputs) != ni or dag.count("\n") + int(bool(dag) and not dag.endswith("\n")) != ng:
        raise ValueError("invalid phase graph dimensions")
    budget = constraints["period"] - sum(constraints[k] for k in ("setup", "in_max", "out_max"))
    ticks = max(0, min(2**29 - 1, round(budget * catalog.time_scale)))
    if mode == 1:
        ticks = 0
    elif mode == 2:
        ticks = 2**29 - 1
    elif mode != 0:
        raise ValueError("phase mode must be 0, 1, or 2")
    load = min(MAX_CAP, round(constraints["load"] * catalog.cap_scale))
    slew = min(MAX_CAP, round(constraints["input_slew"] * catalog.time_scale))
    bounded = constraints.get("effort") == "bounded"
    if bounded or (ng > 65536 and constraints.get("effort") != "full"):
        cuts, beam, policy = (5, 8, 2) if ng <= 131072 else (4, 6, 2)
    elif constraints.get("effort") == "full":
        cuts, beam, policy = 20, 0, 3
    else:
        cuts, beam, policy = (16, 48, 3) if ng <= 8192 else (10, 24, 2)
    start = f"{len(catalog.cells)} {cuts} ".encode("ascii")
    body = f"{ni + ng + 1}\n" + "0 0\n" * ni + dag
    tail = f"\n{no}\n" + " ".join(v for _, v in ports) + "\n"
    stream = b"".join((start, catalog.records, body.encode("ascii"), tail.encode("ascii"),
                       catalog.maxloads))
    proc = subprocess.run([BIN, str(ticks), "7", str(policy), str(slew), str(load), str(beam)],
                          input=stream, capture_output=True)
    if proc.returncode == 4:
        return False
    if proc.returncode:
        raise ValueError(f"phase mapper failed ({proc.returncode}) " +
                         proc.stderr.decode(errors="replace")[-512:])
    text = _render(header, inputs, ports, catalog, proc.stdout)
    output = Path(output)
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        candidate = Path(tmp) / "mapped.v"
        candidate.write_bytes(text.encode("ascii"))
        candidate.replace(output)
    return True
