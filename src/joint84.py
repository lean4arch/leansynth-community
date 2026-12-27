"""Correlated multi-root extraction across independent factorizations.
Build a common AIG of ISOP, Shannon and source implementations. Measure
marginal cost after detaching each overlapping group, including shared logic.
"""

from collections import Counter, defaultdict
from itertools import product
import cover81
import logic81
import window80
from semantic80 import Skip


def inject(t, g, roots):
    wire = [2 * i for i in range(g.n + 1)]

    def read(x):
        return wire[x // 2] ^ (x & 1)

    for a, b in g.edges[g.n + 1 :]:
        wire.append(t.join(read(a), read(b)))
    return [read(v) for v in roots]


def extract(t, options, base, penalty):
    refs = [0] * len(t.edges)

    def change(z, sign):
        stack = [z]
        cost = 0
        while stack:
            j = stack.pop() >> 1
            if j <= t.n:
                continue
            refs[j] += sign
            assert refs[j] >= 0
            if refs[j] == (1 if sign > 0 else 0):
                stack.extend(t.edges[j])
                cost += 1
        return cost

    dep = defaultdict(set)
    size = {}
    for i, opt in enumerate(options):
        for z in sorted(opt):
            if z not in size:
                size[z] = change(z, 1)
                change(z, -1)
            head = {z // 2}
            for _ in range(4):
                for r in sorted(head):
                    if r > t.n:
                        dep[r].add(i)
                head = {x // 2 for r in head if r > t.n for x in t.edges[r]}
    common = Counter()
    for _, ids in sorted(dep.items()):
        if 2 <= len(ids) <= 20:
            for i in ids:
                for j in ids:
                    if j != i:
                        common[i, j] += 1
    selected = base.copy()
    total = sum(change(z, 1) for z in base)
    seq = sorted(range(len(base)), key=lambda i: (-t.depth[base[i] >> 1], i))
    groups = []
    used = set()
    for i in seq:
        near = sorted((j for j in seq if common[i, j]), key=lambda j: (-common[i, j], j))
        for k in (3, 1, 0):
            ids = tuple(sorted([i] + near[:k]))
            if ids not in used:
                groups.append(ids)
                used.add(ids)
    moves = multi = tried = 0
    limit = min(22000, 1400 + len(seq) * 100)

    def score(z):
        return size[z] + penalty * t.depth[z // 2], z

    for turn in range(2):
        for ids in (groups if not turn else reversed(groups)):
            old = tuple(selected[i] for i in ids)
            cost = sum(change(z, -1) for z in old)

            def key(c, zs):
                depths = [t.depth[z // 2] for z in zs]
                return (c + penalty * max(depths), c, sum(depths), zs)

            best = key(cost, old)
            choices = [
                list(dict.fromkeys([z] + sorted(options[i], key=score)[:2]))
                for z, i in zip(old, ids)
            ]
            for xs in product(*choices):
                if xs == old:
                    continue
                c = sum(change(z, 1) for z in xs)
                trial = key(c, xs)
                undo = sum(change(z, -1) for z in reversed(xs))
                assert undo == c
                best = min(best, trial)
                tried += 1
                if tried >= limit:
                    break
            win = best[-1]
            delta = sum(change(z, 1) for z in win) - cost
            total += delta
            if old != win:
                moves += 1
                multi += sum(u != v for u, v in zip(old, win)) > 1
                for i, z in zip(ids, win):
                    selected[i] = z
            if tried >= limit:
                break
        if tried >= limit:
            break
    assert total == len(t.live(selected))
    return selected, dict(tried=tried, joint=multi, moves=moves, penalty=penalty, nodes=total)


def candidates(g, outs):
    init = [v for _, v in outs]
    before = len(g.live(init))
    if g.n > 300 or not 0 < before <= 10000 or not 1 < len(outs) <= 384:
        raise Skip("shared DAG work limit")
    ports = [n for n, _ in outs]
    emitted = set()
    for order in list(logic81.orderings(g, outs))[:3]:
        try:
            mgr = logic81.BDD(order, 150000)
            m, roots = mgr.transfer(g, outs)
            t = window80.Graph(g.n)
            seed = inject(t, g, init)
            alt = [seed]
            canonical, ys = mgr.recover(g, m, outs)
            alt.append(inject(t, canonical, [z for _, z in ys]))
            if len(mgr.nodes) < 22000:
                for shared in (True, False):
                    graph, ys = mgr.factor(roots, ports, shared)
                    alt.append(inject(t, graph, [z for _, z in ys]))
            try:
                dual = cover81.covers(mgr, roots, 900)
                for style in (0, 1, 3, 4):
                    image, vs = cover81.factor(g.n, dual, style)
                    alt.append(inject(t, image, vs))
            except (Skip, RecursionError):
                pass
            if len(t.edges) > 48000:
                continue
            val, _ = mgr.transfer(t, [])
            assert all([val[z // 2] ^ (z & 1) for z in r] == roots for r in alt)
            options = [set(o) for o in zip(*alt)]
            for weight, start in ((0, seed), (3, alt[-1]), (1, alt[1])):
                xs, stats = extract(t, options, start, weight)
                if xs == seed or not 0 < stats["nodes"] <= 1.15 * before:
                    continue
                new = list(zip(ports, xs))
                assert mgr.transfer(t, new)[1] == roots
                key = tuple((j, t.edges[j]) for j in t.live(xs)), tuple(xs)
                if key in emitted:
                    continue
                emitted.add(key)
                yield t, new, dict(
                    stats,
                    before=before,
                    depth=max(t.depth[x // 2] for x in xs),
                    alternatives=sum(map(len, options)),
                    canonical=True,
                )
                if len(emitted) >= 5:
                    return
        except (Skip, RecursionError):
            continue


def run(src, d, cfg, grid):
    return cover81.run(src, d, cfg, grid, candidates, "Multi")
