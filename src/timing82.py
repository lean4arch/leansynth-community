"""All-corner Liberty arc envelopes. Use fF/1000 and ps in the C++ matcher."""

from functools import lru_cache
from timing81 import pair
from pack75 import tech, prefix
from polish80 import CACHE, prepare, CORNERS
from techcontext import lanes

# Grid used only as a fast estimate. Signoff on complete NLDM tables is independent.
SLEW = (0.030, 0.1, 0.24, 0.65, 1.5)
CAP = (0.0016, 0.004, 0.01, 0.025, 0.060, 0.15)


def matrix(v):
    m, n = int(next(v)), int(next(v))
    x = [float(next(v)) for _ in range(m)]
    y = [float(next(v)) for _ in range(n)]
    a = [float(next(v)) for _ in range(m * n)]
    return [
        max(
            1, round(1000 * sum(f * g * a[i * n + j] for i, f in pair(x, s) for j, g in pair(y, c)))
        )
        for s in SLEW
        for c in CAP
    ]


@lru_cache(None)
def db():
    prepare()
    arcs = {}
    caps = {}
    for i, corner in enumerate(CORNERS):
        for line in (CACHE / (corner + ".libdata")).read_text().splitlines():
            w = line.split()
            if line.startswith("C " + prefix):
                k = w[1]
            elif len(w) > 1 and w[1] == "input":
                caps[i, k, w[0]] = max(1, round(max(float(w[3]), float(w[4])) * 1e6))
            elif line.startswith("A 0 "):
                v = iter(w[5:])
                a, b, c, d = (matrix(v) for _ in range(4))
                key = i, k, w[2], w[3]
                r = list(map(max, a, b)) + list(map(max, c, d))
                arcs[key] = list(map(max, r, arcs.get(key, r)))
    return caps, arcs


@lru_cache(None)
def timed_cells(slew, load):
    area, expr, pins, match, out, table = tech()
    types = [prefix + "inv_1"] + sorted(
        k
        for k in expr
        if 2 <= len(pins[k]) <= 6
        and k.endswith(("_1", "_2", "_4"))
        and not any(x in k for x in ("lpflow", "clk", "probe", "buf", "dly", "iso"))
    )
    caps, arcs = db()
    cells = []
    for k in types:
        n = len(pins[k])
        v = tuple(sum(1 << j for j in range(1 << n) if (j >> i) & 1) for i in range(n))
        truth = table(expr[k], v) & ((1 << (1 << n)) - 1)
        prices = [n, area[k] // 10, truth]
        for lane in lanes(CORNERS):
            for p in pins[k]:
                charge = max(caps[i, k, p] for i in lane)
                samples = [arcs[i, k, out[k], p] for i in lane]
                envelope = samples[0] if len(lane) == 1 else map(max, zip(*samples))
                prices.extend([charge, *envelope])
        cells.append(" ".join(map(str, prices)))
    return types, cells, area, pins, out
