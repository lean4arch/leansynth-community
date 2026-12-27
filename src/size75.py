"""Load-aware final sizing on the standalone combinational area cover.
Uses project NLDM data. Units are pF. Match both pin roles and functions
before changing a drive. The external timing checks run independently afterwards.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path as P
import re
import time
from cells75 import library
from pack75 import cell, pin, wire
import cellcontext


@lru_cache(None)
def load():
    catalog = cellcontext.get()
    if catalog is not None:
        return catalog.gates, catalog.inputs, catalog.limits, catalog.alternatives
    root = P(__file__).resolve().parent
    gates = library(root)
    inputs = defaultdict(dict)
    limits = defaultdict(dict)
    groups = defaultdict(list)
    for path in sorted((root / "nldm").glob("*.lib")):
        for c in re.split(r'(?m)^    cell \("', path.read_text())[1:]:
            k = c.split('"')[0]
            if k not in gates:
                continue
            for p in re.split(r'(?m)^        pin \("', c)[1:]:
                key = p.split('"')[0]
                if key in gates[k][1]:
                    m = re.search(r"\s+capacitance\s*:\s*([.\d]+);", p)
                    if m:
                        inputs[k][key] = max(inputs[k].get(key, 0), float(m[1]))
                if key in gates[k][2]:
                    m = re.search(r"\s+max_capacitance\s*:\s*([.\d]+);", p)
                    if m:
                        limits[k][key] = min(limits[k].get(key, 1e6), float(m[1]))
    for k, (a, i, o) in gates.items():
        if k in limits:
            groups[(k.rsplit("_", 1)[0], i, tuple(o.items()))].append(k)
    alternatives = {}
    for row in groups.values():
        for k in row:
            alternatives[k] = sorted(row, key=lambda u: (gates[u][0], u))
    return gates, inputs, limits, alternatives


def size(src, dst, load_pf=0.020):
    t = time.perf_counter()
    gates, inputs, limits, alts = load()
    lines = P(src).read_text().splitlines()
    nodes = {}
    outs = Counter()
    for i, l in enumerate(lines):
        m = cell.match(l)
        if m:
            k = m[1]
            pins = {p: int(x) for p, x in pin.findall(m[2])}
            assert set(pins) == set(gates[k][1]) | set(gates[k][2]), (k, pins)
            nodes[i] = (k, pins)
        elif l.lstrip().startswith("assign ") and not l.lstrip().startswith("assign " + wire):
            for x in re.findall(wire + r"(\d+)", l):
                outs[int(x)] += load_pf
    assert nodes
    before = sum(gates[k][0] for k, _ in nodes.values())
    changed = set()
    unresolved = 0
    for passid in range(12):
        caps = outs.copy()
        for k, pins in nodes.values():
            for p in gates[k][1]:
                caps[pins[p]] += inputs[k][p]
        moves = unresolved = 0
        for i, (k, pins) in nodes.items():

            def safe(j, margin):
                return all(caps[pins[p]] <= margin * bound for p, bound in limits[j].items())

            if safe(k, 1.0):
                continue
            ready = [j for j in alts.get(k, []) if gates[j][0] >= gates[k][0] and safe(j, 0.91)]
            if not ready:
                unresolved += 1
                continue
            new = ready[0]
            lines[i] = lines[i].replace(k, new, 1)
            changed.add(i)
            moves += 1
            nodes[i] = (new, pins)
        if not moves:
            break
    else:
        raise RuntimeError("sizing did not converge")
    dst = P(dst)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text("\n".join(lines) + "\n")
    after = sum(gates[k][0] for k, _ in nodes.values())
    return dict(
        replaced=len(changed),
        unresolved=unresolved,
        area=round(after, 5),
        before=round(before, 5),
        seconds=round(time.perf_counter() - t, 5),
    )
