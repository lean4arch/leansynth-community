"""Bounded pin pricing for the phase mapper. Units are ps and pF.
Use a Liberty sample at the design input transition, with three load bins.
Full MCMM propagation evaluates serialized candidates afterwards.
"""

from bisect import bisect_right
from functools import lru_cache
from polish80 import CACHE, CORNERS
from pack75 import tech, prefix


def pair(coords, x):
    k = min(max(0, bisect_right(coords, x) - 1), len(coords) - 2)
    r = (x - coords[k]) / (coords[k + 1] - coords[k])
    return [(k, 1 - r), (k + 1, r)]


def lookup(v, s, c):
    i, j = int(next(v)), int(next(v))
    x = [float(next(v)) for _ in range(i)]
    y = [float(next(v)) for _ in range(j)]
    a = [float(next(v)) for _ in range(i * j)]
    return sum(f * g * a[u * j + w] for u, f in pair(x, s) for w, g in pair(y, c))


@lru_cache(None)
def timed_cells(slew, load):
    area, expr, pins, match, out, table = tech()
    types = [prefix + "inv_1"] + sorted(
        k
        for k in expr
        if 2 <= len(pins[k]) <= 6
        and k.endswith("_1")
        and not any(x in k for x in ("lpflow", "clk", "buf", "dly", "iso"))
    )
    arcs = {}
    for line in (CACHE / (CORNERS[0] + ".libdata")).read_text().splitlines():
        if line.startswith("C " + prefix):
            gate = line.split()[1]
        if line.startswith("A 0 ") and gate in types:
            v = line.split()
            for bin_, cap in enumerate((0.0035, 0.010, max(0.015, load))):
                vals = iter(v[5:])
                arc = max(lookup(vals, slew, cap), lookup(vals, slew, cap))
                idx = gate, v[3], bin_
                arcs[idx] = max(arcs.get(idx, 1), round(1000 * arc))
    cells = []
    for k in types:
        n = len(pins[k])
        v = tuple(sum(1 << j for j in range(1 << n) if (j >> i) & 1) for i in range(n))
        truth = table(expr[k], v) & ((1 << (1 << n)) - 1)
        pin = [arcs[k, p, j] for j in range(3) for p in pins[k]]
        cells.append(" ".join(map(str, [n, area[k] // 10, max(pin[:n]), truth] + pin)))
    return types, cells, area, pins, out
