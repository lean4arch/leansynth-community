"""Structural hashing by exact function, shared ROBDDs and factored Shannon cuts.
No input names or reference tool results are consulted. Outputs are re-compared
as canonical nodes in the same manager before the candidate is serialized.
"""

from collections import Counter
from pathlib import Path as P
import time
import json
from tempfile import TemporaryDirectory
import cone81
import window80 as w
from semantic80 import Skip
from drive79 import holdfix
from heapq import heapify, heappop, heappush
from remap79 import remap
from size75 import size
from pack75 import pack


class BDD:
    def __init__(self, order, budget):
        self.order = order
        self.nodes = [(len(order), 0, 0)]
        self.unique = {}
        self.cache = {}
        self.limit = budget
        rank = {v: i for i, v in enumerate(order)}
        self.leaf = [0] + [self.node(rank[j], 0, 1) for j in range(1, len(order) + 1)]

    def node(self, i, l, h):
        if l == h:
            return l
        phase = l & 1
        k = (i, l ^ phase, h ^ phase)
        if k not in self.unique:
            if len(self.nodes) >= self.limit:
                raise Skip("decision graph size")
            self.unique[k] = len(self.nodes) * 2
            self.nodes.append(k)
        return self.unique[k] ^ phase

    def children(self, q):
        i, l, h = self.nodes[q >> 1]
        return i, l ^ (q & 1), h ^ (q & 1)

    def conj(self, p, q):
        if p > q:
            p, q = q, p
        if not p or p ^ q == 1:
            return 0
        if p == 1 or p == q:
            return q
        key = p, q
        if key in self.cache:
            return self.cache[key]
        if len(self.cache) > 4 * self.limit:
            raise Skip("apply budget")
        i, a, b = self.children(p)
        j, c, d = self.children(q)
        if i < j:
            c = d = q
        if i > j:
            a = b = p
        val = self.node(min(i, j), self.conj(a, c), self.conj(b, d))
        self.cache[key] = val
        return val

    def transfer(self, g, outs):
        m = self.leaf.copy()

        def val(x):
            return m[x >> 1] ^ (x & 1)

        for x, y in g.edges[g.n + 1 :]:
            m.append(self.conj(val(x), val(y)))
        return m, [val(z) for _, z in outs]

    def recover(self, g, m, outs):
        """Merge equal and opposite functions, including nonlocal sharing."""
        t = w.Graph(g.n)
        ids = [i * 2 for i in range(g.n + 1)]
        reps = {m[i] & ~1: ids[i] ^ (m[i] & 1) for i in range(g.n + 1)}

        def lookup(x):
            return ids[x >> 1] ^ (x & 1)

        for i in range(g.n + 1, len(g.edges)):
            r = m[i]
            if r & ~1 not in reps:
                x, y = g.edges[i]
                reps[r & ~1] = t.join(lookup(x), lookup(y)) ^ (r & 1)
            ids.append(reps[r & ~1] ^ (r & 1))
        return t, [(name, lookup(z)) for name, z in outs]

    def factor(self, roots, outnames, stop_shared):
        """Collapse chains with a common cofactor into balanced products."""
        g = w.Graph(len(self.order))
        incoming = Counter(q >> 1 for q in roots)
        for i in reversed(range(1, len(self.nodes))):
            if incoming[i]:
                _, l, h = self.nodes[i]
                incoming[l >> 1] += 1
                incoming[h >> 1] += 1
        memo = {0: 0}

        def render(q):
            if q & 1:
                return render(q ^ 1) ^ 1
            if q in memo:
                return memo[q]
            i, l, h = self.children(q)
            x = self.order[i] * 2

            def run(bit, common, nxt):
                product = [x ^ bit]
                while nxt > 1 and (not stop_shared or incoming[nxt >> 1] < 2):
                    j, a, b = self.children(nxt)
                    if a == common:
                        product.append(2 * self.order[j])
                        nxt = b
                    elif b == common:
                        product.append(2 * self.order[j] ^ 1)
                        nxt = a
                    else:
                        break
                return len(product), product, nxt, common

            _, product, nxt, common = max(run(0, l, h), run(1, h, l))
            layer = [(0, v) for v in product]
            heapify(layer)
            while len(layer) > 1:
                a, b = heappop(layer), heappop(layer)
                z = g.join(a[1], b[1])
                heappush(layer, (g.depth[z >> 1], z))
            s = layer[0][1]
            memo[q] = g.mux(s, render(nxt), render(common))
            return memo[q]

        return g, [(p, render(q)) for p, q in zip(outnames, roots)]


def orderings(g, outs):
    natural = list(range(1, g.n + 1))
    fanin = Counter(x >> 1 for e in g.edges[g.n + 1 :] for x in e)
    sup = [0] + [1 << i for i in range(g.n)]
    for a, b in g.edges[g.n + 1 :]:
        sup.append(sup[a >> 1] | sup[b >> 1])
    reach = Counter()
    for z in {z >> 1 for _, z in outs}:
        mask = sup[z]
        while mask:
            bit = mask & -mask
            reach[bit.bit_length()] += 1
            mask ^= bit

    def traced():
        seen = set()
        order = []
        todo = [x >> 1 for _, x in outs]
        while todo:
            k = todo.pop()
            if not k or k in seen:
                continue
            seen.add(k)
            if k <= g.n:
                order.append(k)
            else:
                todo.extend(x >> 1 for x in g.edges[k])
        return order + [k for k in natural if k not in seen]

    return dict.fromkeys(
        map(
            tuple,
            [
                natural,
                natural[::-1],
                traced(),
                sorted(natural, key=lambda k: (-fanin[k], -reach[k])),
                sorted(natural, key=lambda k: (-reach[k], -fanin[k])),
            ],
        )
    )


def candidates(g, outs):
    if g.n > 320 or len(g.edges) > 9000:
        raise Skip("decision graph work bound")
    seen = set()
    live = len(g.live(x for _, x in outs))
    if not live:
        return
    for idx, order in enumerate(orderings(g, outs)):
        try:
            b = BDD(order, 60000)
            m, roots = b.transfer(g, outs)
            for k in range(3):
                if k == 0:
                    t, outputs = b.recover(g, m, outs)
                else:
                    t, outputs = b.factor(roots, [p for p, _ in outs], k == 1)
                nodes = len(t.live(z for _, z in outputs))
                depth = max(t.depth[z >> 1] for _, z in outputs)
                if nodes == 0 or nodes > live * 1.38 or (not k and nodes >= live):
                    continue
                key = tuple(t.edges), tuple(z for _, z in outputs)
                if key in seen:
                    continue
                assert b.transfer(t, outputs)[1] == roots
                seen.add(key)
                yield t, outputs, dict(
                    order=idx,
                    style=k,
                    nodes=nodes,
                    depth=depth,
                    before=live,
                    canonical=len(b.nodes),
                )
        except Skip:
            continue


def run(src, d, load):
    if src.stat().st_size > 4 * 1024 * 1024:
        raise Skip("decision input size")
    head, ins, outs, g = cone81.parse(src)
    pool = list(candidates(g, outs))
    chosen = []
    for key in [lambda x: x["nodes"], lambda x: x["depth"], lambda x: x["nodes"] + x["depth"] * 3]:
        if not pool:
            break
        best = min(pool, key=lambda z: key(z[2]))
        chosen.append(best)
        pool.remove(best)
    result = {}
    for i, (t, ports, stats) in enumerate(chosen):
        tag = "Func" + str(i)
        place = d / tag
        place.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        w.write_native(place / "reference_nand.v", head, ins, ports, t)
        with TemporaryDirectory(dir=place) as tmp:
            q = P(tmp)
            raw = remap(
                place / "reference_nand.v",
                q / "raw.v",
                220 if i != 1 else 115,
                28,
                22 if i != 1 else 10,
                7,
                0,
            )
            packed = pack(q / "raw.v", q / "packed.v", 3)
            txt, pads = holdfix((q / "packed.v").read_text())
            if pads:
                (q / "packed.v").write_text(txt)
            sized = size(q / "packed.v", place / "net.v", load)
        r = dict(
            kind="function",
            source=str(src),
            variant=tag,
            stats=stats,
            raw=raw,
            packed=packed,
            hold_pads=pads,
            sized=sized,
            seconds=round(time.monotonic() - start, 5),
        )
        (place / "done.json").write_text(json.dumps(r))
        result[tag] = r
    return result
