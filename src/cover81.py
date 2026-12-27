"""Multi-output incompletely specified SOP extraction with Boolean division.
ISOP(low,high) returns cubes covering low and contained in high. Each
phase choice is re-evaluated in the original shared canonical manager.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from heapq import heapify, heappop, heappush
from pathlib import Path as P
import time
import json
import logic81
import cone81
import window80 as w
from semantic80 import Skip
from size75 import size
from drive79 import holdfix
from pack75 import pack
from tempfile import TemporaryDirectory
import remap81
import remap79


def covers(b, roots, limit=2400):
    step = [0]

    def AND(a, c):
        return b.conj(a, c)

    def OR(a, c):
        return AND(a ^ 1, c ^ 1) ^ 1

    @lru_cache(None)
    def iso(lo, hi):
        if not lo:
            return (), 0
        if hi == 1:
            return ((),), 1
        if not hi or lo == 1:
            raise ValueError("empty interval")
        i, l, r = b.children(lo)
        j, u, v = b.children(hi)
        if i < j:
            u = v = hi
        if i > j:
            l = r = lo
        k = min(i, j)
        x = 2 * b.order[k]
        neg, a = iso(AND(l, v ^ 1), u)
        pos, c = iso(AND(r, u ^ 1), v)
        free, d = iso(OR(AND(l, a ^ 1), AND(r, c ^ 1)), AND(u, v))
        n = len(neg) + len(pos) + len(free)
        step[0] += n
        if n > limit or step[0] > 120000:
            raise Skip("SOP expansion")
        cubes = tuple((x ^ 1,) + p for p in neg) + tuple((x,) + p for p in pos) + free
        return cubes, OR(b.node(k, a, c), d)

    result = []
    length = 0
    for q in roots:
        phases = []
        for t in (q, q ^ 1):
            terms, r = iso(t, t)
            assert r == t
            length += sum(map(len, terms))
            if length > 48000:
                raise Skip("literal budget")
            phases.append(terms)
        result.append(tuple(phases))
    return result


def factor(n, dual, style):
    g = w.Graph(n)

    def combine(terms, phase=0):
        layer = [(g.depth[z >> 1], z ^ phase) for z in sorted(set(terms))]
        if not layer:
            return 1 ^ phase
        heapify(layer)
        while len(layer) > 1:
            a = heappop(layer)[1]
            b = heappop(layer)[1]
            c = g.join(a, b)
            heappush(layer, (g.depth[c >> 1], c))
        return layer[0][1] ^ phase

    def cost(ts):
        return sum(len(t) + 1 for t in ts)

    signs = []
    for i, (normal, neg) in enumerate(dual):
        signs.append(int(cost(normal) > cost(neg)) if style < 3 else int(style == 4))
    terms = [[frozenset(q) for q in pair[s]] for pair, s in zip(dual, signs)]
    # Extract pair divisors common to products, including across outputs.
    if style in (1, 2, 3, 4):
        for _ in range(24):
            if sum(len(c) ** 2 for ts in terms for c in ts) > 360000:
                raise Skip("pair work")
            cnt = Counter(k for ts in terms for c in ts for k in combinations(sorted(c), 2))
            used = set()
            pairs = {}
            for (a, b), hits in sorted(
                cnt.items(), key=lambda u: (-u[1], max(g.depth[v >> 1] for v in u[0]), u[0])
            ):
                if hits <= 1:
                    break
                if a not in used and b not in used:
                    pairs[a] = b
                    used.update((a, b))
            if not pairs:
                break

            def shrink(c):
                active = set(c)
                for a in sorted(c):
                    b = pairs.get(a)
                    if b in active:
                        active.remove(a)
                        active.remove(b)
                        active.add(g.join(a, b))
                return frozenset(active)

            terms = [[shrink(c) for c in ts] for ts in terms]

    @lru_cache(None)
    def build(ts):
        if not ts:
            return 0
        if frozenset() in ts:
            return 1
        if style == 2 or len(ts) < 2:
            return combine([combine(c) for c in ts], 1)
        count = Counter(k for t in ts for k in t)
        z = min(count, key=lambda x: (-count[x], g.depth[x >> 1], x))
        if count[z] < 2:
            return combine([combine(c) for c in ts], 1)
        common = set.intersection(*(set(t) for t in ts if z in t))
        left = build(frozenset(t - common for t in ts if z in t))
        right = build(frozenset(t for t in ts if z not in t))
        return g.join(g.join(combine(common), left) ^ 1, right ^ 1) ^ 1

    return g, [build(frozenset(ts)) ^ s for ts, s in zip(terms, signs)]


def candidates(g, outs):
    if g.n > 230 or len(g.edges) > 6200:
        raise Skip("functional work limit")
    initial = len(g.live(q for _, q in outs))
    if not initial:
        return
    seen = set()
    for i, order in enumerate(logic81.orderings(g, outs)):
        try:
            b = logic81.BDD(order, 95000)
            _, roots = b.transfer(g, outs)
            dual = covers(b, roots)
            for style in range(5):
                image, values = factor(g.n, dual, style)
                nodes = len(image.live(values))
                if not nodes or nodes > initial * 1.28:
                    continue
                k = tuple(image.edges), tuple(values)
                if k in seen:
                    continue
                ports = [(o, z) for (o, _), z in zip(outs, values)]
                assert b.transfer(image, ports)[1] == roots
                seen.add(k)
                yield image, ports, dict(
                    order=i,
                    style=style,
                    nodes=nodes,
                    before=initial,
                    depth=max(image.depth[z >> 1] for z in values),
                )
        except (Skip, RecursionError):
            continue


def run(src, d, cfg, grid, builder=candidates, variant="Cover"):
    if src.stat().st_size > 4000000:
        raise Skip("functional byte budget")
    head, ins, outs, g = cone81.parse(src)
    pool = list(builder(g, outs))
    chosen = []
    for weight in (0, 2, 10, 0, 5):
        if not pool:
            break
        best = min(pool, key=lambda item: item[2]["nodes"] + item[2]["depth"] * weight)
        chosen.append(best)
        pool.remove(best)
    result = {}
    for i, (t, ports, stats) in enumerate(chosen):
        for m in (0, 1):
            name = variant + str(i) + "P" + str(m)
            place = d / name
            place.mkdir(parents=True, exist_ok=True)
            started = time.monotonic()
            w.write_native(place / "reference_nand.v", head, ins, ports, t)
            with TemporaryDirectory(dir=place) as tmp:
                q = P(tmp)
                if m:
                    raw = remap79.remap(place / "reference_nand.v", q / "raw.v", 142, 32, 15, 7, 0)
                else:
                    raw = remap81.remap(
                        place / "reference_nand.v",
                        q / "raw.v",
                        -round(max(grid) * 1000),
                        30,
                        22,
                        7,
                        0,
                        cfg["input_slew"],
                        cfg["load"],
                        0,
                    )
                packed = pack(q / "raw.v", q / "packed.v", 3)
                txt, pads = holdfix((q / "packed.v").read_text())
                if pads:
                    (q / "packed.v").write_text(txt)
                sized = size(q / "packed.v", place / "net.v", cfg["load"])
            row = dict(
                kind=variant.lower(),
                source=str(src),
                variant=name,
                stats=stats,
                raw=raw,
                packed=packed,
                hold_pads=pads,
                sized=sized,
                seconds=round(time.monotonic() - started, 5),
            )
            (place / "done.json").write_text(json.dumps(row))
            result[name] = row
    return result
