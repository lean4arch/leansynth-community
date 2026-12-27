"""Recursively split long logic cones at a dominant Boolean variable.
A pivot may be any internal signal. A single polarity of its occurrence
allows a monotone (or antitone) two-gate composition. Otherwise, use ITE.
All occurrences above the cut are substituted together, including those
reconverging through sibling branches. Shared cone roots stay available.
"""

from pathlib import Path as P
from collections import Counter
from tempfile import TemporaryDirectory
import json
import time
import cone81
import window80 as w
from semantic80 import Skip
from pack75 import pack
from size75 import size
from drive79 import holdfix
import remap79
import remap81


def rewrite(g, outs, span=9, barrier=6, threshold=1):
    # Working graph may grow. Preserve source node numbering and header.
    u = w.Graph(g.n)
    u.edges = g.edges.copy()
    u.depth = g.depth.copy()
    u.unique = g.unique.copy()
    t = w.Graph(g.n)
    out = [z for _, z in outs]
    live = g.live(out)
    fan = Counter(x >> 1 for i in live for x in g.edges[i])
    fan.update(z >> 1 for z in out)
    cost = Counter()
    before = max(g.depth[y >> 1] for y in out)
    limit = max(30000, 50 * len(g.edges))
    fixed = {k for k, count in fan.items() if count >= barrier}
    height = {}

    def depth(x):
        i = x >> 1
        if i <= u.n or i in fixed:
            return 0
        if i not in height:
            height[i] = 1 + max(map(depth, u.edges[i]))
        return height[i]

    # Stop on a PI or a shared boundary. The parent can be such a boundary.
    def cofactors(root, x):
        memo = {x: (0, 1, 1)}

        def get(q):
            i = q >> 1
            if i in memo:
                l, h, sign = memo[i]
            elif i in fixed or i <= u.n or depth(q) <= depth(2 * x):
                return q, q, 0
            else:
                cost["work"] += 1
                if cost["work"] > limit * 4:
                    raise Skip("cofactor work")
                a, b = u.edges[i]
                l0, h0, s0 = get(a)
                l1, h1, s1 = get(b)
                l, h, sign = u.join(l0, l1), u.join(h0, h1), s0 | s1
                memo[i] = (l, h, sign)
            if q & 1:
                return l ^ 1, h ^ 1, ((sign & 1) << 1) | (sign >> 1)
            return l, h, sign

        a, b = u.edges[root]
        l, h, s = get(a)
        p, q, r = get(b)
        return u.join(l, p), u.join(h, q), s | r

    mapped = {i: 2 * i for i in range(g.n + 1)}

    def go(z):
        i = z >> 1
        if i not in mapped:
            mapped[i] = compute(i)
        return mapped[i] ^ (z & 1)

    def compute(i):
        if len(u.edges) > limit:
            raise Skip("cofactor graph")
        a, b = u.edges[i]
        level = 1 + max(depth(a), depth(b))
        if level >= span:
            q = max((a, b), key=depth)
            pivots = []
            while depth(q) >= 2:
                if level * 0.26 <= depth(q) <= level * 0.74:
                    pivots.append(q >> 1)
                if depth(q) < level * 0.25:
                    break
                q = max(u.edges[q >> 1], key=depth)
            best = level - threshold + 1
            solution = None
            for x in sorted(pivots, key=lambda x: abs(2 * depth(2 * x) - level))[:5]:
                l, h, s = cofactors(i, x)
                if not s:
                    continue
                high = max(depth(2 * x), depth(l), depth(h)) + 2
                if high < best:
                    best = high
                    solution = (l, h, s, x)
                    if best <= level // 2 + 2:
                        break
            if solution:
                l, h, s, x = solution
                cost["pivots"] += 1
                lo = go(l)
                hi = go(h)
                c = go(2 * x)
                if s == 3:
                    cost["mux"] += 1
                    return t.mux(c, hi, lo)
                if s == 2:
                    hi, lo, c = lo, hi, c ^ 1
                # lo implies hi. lo OR (c AND hi) or hi AND (lo OR c).
                if t.depth[lo >> 1] < t.depth[hi >> 1]:
                    return t.join(hi, t.join(lo ^ 1, c ^ 1) ^ 1)
                return t.join(lo ^ 1, t.join(c, hi) ^ 1) ^ 1
        return t.join(go(a), go(b))

    if before > 760:
        raise Skip("long recursion")
    values = [(name, go(z)) for name, z in outs]
    cost.update(
        before=len(live),
        nodes=len(t.live(z for _, z in values)),
        depth_before=before,
        depth=max(t.depth[z >> 1] for _, z in values),
    )
    return t, values, dict(cost)


def run(src, d, cfg, grid):
    if src.stat().st_size > 5000000:
        raise Skip("cofactor byte limit")
    head, ins, outs, g = cone81.parse(src)
    if len(g.edges) > 16000:
        raise Skip("cofactor size")
    if not outs or max(g.depth[z >> 1] for _, z in outs) < 15:
        return {}
    seen = set()
    results = {}
    for j, (span, barrier) in enumerate(((7, 5), (11, 3), (17, 10), (26, 4), (8, 256))):
        try:
            image, ports, stats = rewrite(g, outs, span, barrier)
        except (Skip, RecursionError):
            continue
        if not stats.get("pivots") or stats["nodes"] > stats["before"] * 2:
            continue
        key = tuple(image.edges), tuple(z for _, z in ports)
        if key in seen:
            continue
        seen.add(key)
        for m in (0, 1):
            tag = "Pivot" + str(j) + "P" + str(m)
            dest = d / tag
            dest.mkdir(exist_ok=True, parents=True)
            t = time.monotonic()
            nand = dest / "reference_nand.v"
            w.write_native(nand, head, ins, ports, image)
            with TemporaryDirectory(dir=dest) as temp:
                p = P(temp)
                if m:
                    raw = remap79.remap(nand, p / "raw.v", 104, 20, 10, 7, 0)
                else:
                    raw = remap81.remap(
                        nand,
                        p / "raw.v",
                        -max(
                            100,
                            round(
                                1000
                                * (min(grid) - sum(cfg[k] for k in ("in_max", "out_max", "setup")))
                            ),
                        ),
                        22,
                        11,
                        7,
                        0,
                        cfg["input_slew"],
                        cfg["load"],
                        3,
                    )
                packed = pack(p / "raw.v", p / "packed.v", 3)
                text, pads = holdfix((p / "packed.v").read_text())
                if pads:
                    (p / "packed.v").write_text(text)
                sized = size(p / "packed.v", dest / "net.v", cfg["load"])
            rec = dict(
                kind="pivot",
                source=str(src),
                variant=tag,
                span=span,
                barrier=barrier,
                stats=stats,
                raw=raw,
                packed=packed,
                hold_pads=pads,
                sized=sized,
                seconds=round(time.monotonic() - t, 6),
            )
            (dest / "done.json").write_text(json.dumps(rec))
            results[tag] = rec
    return results
