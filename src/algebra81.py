"""Extract shared one- and two-cube divisors across an entire output cover.
Products are literal sets. Each group of pairs with equal symmetric residuals
yields an exact divisor, including opposite phases of an existing product.
"""

from collections import defaultdict, Counter
from itertools import combinations
from functools import lru_cache
from heapq import heapify, heappop, heappush
import window80 as w
from semantic80 import Skip
import logic81
import cover81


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

    signs = [int(cost(x) > cost(y)) if style < 3 else int(style == 4) for x, y in dual]
    rows = [
        list(dict.fromkeys(frozenset(item) for item in pair[s])) for pair, s in zip(dual, signs)
    ]
    total = sum(len(c) for ts in rows for c in ts)
    if total > 8000 or sum(len(ts) ** 2 for ts in rows) > 55000:
        raise Skip("divisor work")
    for iteration in range(24):
        hits = defaultdict(list)
        for i, ts in enumerate(rows):
            for j, k in combinations(range(len(ts)), 2):
                x, y = ts[j], ts[k]
                if abs(len(x) - len(y)) > 4:
                    continue
                common = x & y
                p = x - common
                q = y - common
                if not p or not q or len(p) + len(q) > 6:
                    continue
                a, b = sorted([tuple(sorted(p)), tuple(sorted(q))])
                hits[1, a, b].append((i, j, k))
            if style != 1 or iteration >= 2:
                for j, p in enumerate(ts):
                    if len(p) <= 20:
                        for a, b in combinations(sorted(p), 2):
                            hits[0, (a, b), ()].append((i, j, -1))

        def rank(key):
            mode, a, b = key
            width = len(a) + len(b)
            # A two-product expression can absorb the common prefix once.
            count = len(hits[key])
            score = (width - 1) * (count - 1)
            if mode and style in (0, 1):
                score *= 1.45
            return (-score, max(g.depth[z >> 1] for z in a + b), key)

        blocked = set()
        swaps = 0
        for key in sorted((k for k, v in hits.items() if len(v) >= 2), key=rank):
            mode, a, b = key
            repl = []
            busy = set()
            for i, j, k in hits[key]:
                if (i, j) in blocked or (i, k) in blocked or (i, j) in busy or (i, k) in busy:
                    continue
                repl.append((i, j, k))
                busy.add((i, j))
                if k >= 0:
                    busy.add((i, k))
            if len(repl) < 2:
                continue
            node = combine(a)
            if mode:
                node = g.join(node ^ 1, combine(b) ^ 1) ^ 1
            for i, j, k in repl:
                if k >= 0:
                    x = rows[i][j] & rows[i][k]
                    rows[i][k] = None
                else:
                    x = rows[i][j].difference(a)
                rows[i][j] = x | {node}
            blocked.update(busy)
            swaps += 1
        if not swaps:
            break
        rows = [list(dict.fromkeys(c for c in ts if c is not None)) for ts in rows]

    @lru_cache(None)
    def build(ts):
        if not ts:
            return 0
        if frozenset() in ts:
            return 1
        if len(ts) < 2:
            return combine(next(iter(ts)))
        count = Counter(z for t in ts for z in t)
        z = min(count, key=lambda x: (-count[x], g.depth[x >> 1], x))
        if count[z] <= 1:
            return combine([combine(c) for c in ts], 1)
        sub = [c for c in ts if z in c]
        common = set.intersection(*map(set, sub))
        left = build(frozenset(t - common for t in sub))
        right = build(frozenset(t for t in ts if z not in t))
        return g.join(g.join(combine(common), left) ^ 1, right ^ 1) ^ 1

    return g, [build(frozenset(ts)) ^ s for ts, s in zip(rows, signs)]


def candidates(g, outs):
    if g.n > 230 or len(g.edges) > 4800:
        raise Skip("algebraic work limit")
    initial = len(g.live(q for _, q in outs))
    if not initial:
        return
    seen = set()
    for i, order in enumerate(logic81.orderings(g, outs)):
        try:
            b = logic81.BDD(order, 95000)
            _, roots = b.transfer(g, outs)
            dual = cover81.covers(b, roots)
            for style in (0, 1, 2, 3, 4):
                image, values = factor(g.n, dual, style)
                nodes = len(image.live(values))
                if not nodes or nodes > initial * 1.2:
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


def run(src, d, cfg, grid):
    return cover81.run(src, d, cfg, grid, builder=candidates, variant="Divisor")
