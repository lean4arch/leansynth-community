"""Exact, multi-root cofactor rewriting of native combinational NAND images.

Windows end at a support limit, not at top-level output ports. All cut
variables are treated as independent. No sampled don't-cares are used.
Mapping and sizing use the in-tree V79 cover and bundled cell library.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import time

HERE = Path(__file__).resolve().parent
from semantic79 import read, Skip
from remap79 import remap
from pack75 import wire, pack
from size75 import size


class Graph:
    """Positive AND nodes, phase in bit zero. Roll back speculative nodes."""

    def __init__(self, n):
        self.n = n
        self.edges = [None] * (n + 1)
        self.depth = [0] * (n + 1)
        self.unique = {}

    def join(self, a, b):
        if a > b:
            a, b = b, a
        if not a or a ^ b == 1:
            return 0
        if a == 1 or a == b:
            return b
        key = a, b
        if key not in self.unique:
            self.unique[key] = 2 * len(self.edges)
            self.edges.append(key)
            self.depth.append(1 + max(self.depth[a >> 1], self.depth[b >> 1]))
        return self.unique[key]

    def mux(self, s, a, b):
        if a == b:
            return a
        if a == 1 or b == 1:
            return self.join(s ^ 1, b ^ 1) ^ 1 if a == 1 else self.join(s, a ^ 1) ^ 1
        return self.join(self.join(s, a) ^ 1, self.join(s ^ 1, b) ^ 1) ^ 1

    def undo(self, mark):
        while len(self.edges) > mark:
            del self.unique[self.edges.pop()]
            self.depth.pop()

    def live(self, outputs):
        live = {z >> 1 for z in outputs}
        for i in range(len(self.edges) - 1, self.n, -1):
            if i in live:
                live.update(x >> 1 for x in self.edges[i])
        return sorted(i for i in live if i > self.n)


def parse(src):
    if src.name == "nand.txt":
        lines = src.read_text().splitlines()
        ni, no, nv = map(int, lines[0].split())
        ins = [("x" + str(i), i + 2) for i in range(ni)]
        outs = [("y" + str(i), int(y)) for i, y in enumerate(lines[1].split())]
        if nv != ni + len(lines) or no != len(outs):
            raise ValueError("inconsistent NAND dimensions")
        head = ["module top(" + ", ".join(p for p, _ in ins + outs) + ");"]
        head.extend("  input " + p + ";" for p, _ in ins)
        head.extend("  output " + p + ";" for p, _ in outs)
        ops = ((i, *map(int, line.split())) for i, line in enumerate(lines[2:], ni + 2))
    else:
        head, ins, outs, ops = read(src)
    g = Graph(len(ins))
    names = {0: 0, 1: 1}
    names.update((x, 2 * i) for i, (_, x) in enumerate(ins, 1))
    for z, x, y in ops:
        names[z] = names[x] if y is None else g.join(names[x], names[y]) ^ 1
    return head, [p for p, _ in ins], [(p, names[z]) for p, z in outs], g


def write_native(dst, head, inputs, outs, g):
    """Re-encode only live ANDs. Materialize each needed inverse once."""
    lines = []
    names = {}

    def bind(z, expr):
        names[z] = wire + str(len(names))
        lines.append("  assign " + names[z] + " = " + expr + ";")

    def ref(z):
        if z not in names:
            a = names[z ^ 1]
            bind(z, f"~({a} & {a})")
        return names[z]

    bind(0, "1'b0")
    bind(1, "1'b1")
    for i, p in enumerate(inputs, 1):
        bind(i * 2, p)
    for i in g.live(z for p, z in outs):
        x, y = g.edges[i]
        bind(2 * i + 1, f"~({ref(x)} & {ref(y)})")
    for p, z in outs:
        lines.append(f"  assign {p} = {ref(z)};")
    decl = ["  wire " + wire + str(i) + ";" for i in range(len(names))]
    dst.write_text("\n".join(head + decl + lines + ["endmodule", ""]))


def windows(g, live, outs, k):
    """Partition into topological strata, then cluster nearby overlapping cuts.

    Each stratum depends only on earlier strata. Export every crossing node
    and primary output, so a proposal cannot create a dependency cycle.
    """
    band = [0] * len(g.edges)
    support = {}
    roots = {x >> 1 for _, x in outs if x >> 1 > g.n}
    for i in live:
        x, y = (v >> 1 for v in g.edges[i])
        h = max(1, band[x], band[y])
        leaves = (support[x] if band[x] == h else {x}) | (support[y] if band[y] == h else {y})
        if len(leaves) > k:
            h += 1
            leaves = {x, y}
        band[i] = h
        support[i] = leaves
        roots.update(j for j in (x, y) if j > g.n and band[j] < h)
    by_band = defaultdict(list)
    for r in sorted(roots):
        by_band[band[r]].append(r)
    for h in sorted(by_band):
        bins, recent = [], {}
        for r in by_band[h]:
            s = support[r]
            options = []
            for j in {recent[x] for x in s if x in recent}:
                b, group = bins[j]
                if len(group) < 24 and len(b | s) <= k:
                    options.append((len(b & s), -len(b | s), j))
            if options:
                j = max(options)[2]
                bins[j][0].update(s)
                bins[j][1].append(r)
            else:
                j = len(bins)
                bins.append((set(s), [r]))
            for x in s:
                recent[x] = j
        for b, group in bins:
            yield sorted(b), group


@lru_cache(None)
def columns(n):
    mask = (1 << (1 << n)) - 1
    return mask, tuple(mask // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n))


def cuts(g, leaves, roots):
    """Exact truth for every root plus topological order of the old logic."""
    mask, cols = columns(len(leaves))
    val = dict(zip(leaves, cols))
    inside = set()
    stack = roots[:]
    while stack:
        i = stack.pop()
        if i not in val and i not in inside:
            inside.add(i)
            stack.extend(x >> 1 for x in g.edges[i])
    order = sorted(inside)

    def truth(x):
        return val[x >> 1] ^ (mask if x & 1 else 0)

    for i in order:
        x, y = g.edges[i]
        val[i] = truth(x) & truth(y)
    return order, [val[r] for r in roots]


class Cofactors:
    def __init__(self, n, funcs):
        self.mask, self.cols = columns(n)
        self.funcs = funcs
        self.n = n
        self.base = {0, self.mask, *self.cols, *(self.mask ^ c for c in self.cols)}

    def split(self, t, i):
        step, c = 1 << i, self.cols[i]
        a, b = t & ~c, t & c
        return a | (a << step), b | (b >> step)

    def rank(self, i):
        # Pay once for a residual function and its inverse across *all* roots.
        residual = set()
        hard = activity = 0
        for f in self.funcs:
            a, b = self.split(f, i)
            activity += a != b
            hard += a != b and a ^ b != self.mask and min(a, b) != 0 and max(a, b) != self.mask
            for t in (a, b):
                if t not in self.base:
                    residual.add(min(t, self.mask ^ t))
        return len(residual) + hard, -activity, i

    def groups(self, f, i, j):
        # Cofactor classes induce a shared two-variable selector. This
        # also finds non-literal divisors such as XOR, OR and implication.
        parts = defaultdict(int)
        for u, row in enumerate(self.split(f, i)):
            for v, t in enumerate(self.split(row, j)):
                ci, cj = self.cols[i], self.cols[j]
                parts[t] |= (ci if u else self.mask ^ ci) & (cj if v else self.mask ^ cj)
        return parts

    def build(self, graph, boundary, style):
        m, cols = self.mask, self.cols
        cache = {0: 0, m: 1}
        for c, x in zip(cols, boundary):
            cache[c], cache[c ^ m] = x, x ^ 1
        ranking = sorted(range(self.n), key=self.rank)
        if style == "late":
            ranking.sort(key=lambda i: -graph.depth[boundary[i] >> 1])
        counts = Counter()
        if style == "pair":
            for t in self.funcs:
                for i, j in combinations(ranking, 2):
                    parts = self.groups(t, i, j)
                    if len(parts) == 2:
                        c = next(iter(parts.values()))
                        if c not in self.base:
                            counts[min(c, c ^ m)] += 1

        def emit(t):
            if t in cache:
                return cache[t]
            # Canonicalize output phase before selecting a decomposition.
            q = min(t, m ^ t)
            options = []
            for rank, i in enumerate(ranking):
                a, b = self.split(q, i)
                if a == b:
                    continue
                simple = not min(a, b) or max(a, b) == m
                score = 0 if simple else 1 if a ^ b == m else 2
                if style == "late":
                    score = 0
                options.append(
                    (score, int(a not in cache) + int(b not in cache), rank, cols[i], a, b)
                )
            _, _, _, sel, lo, hi = min(options)
            if counts and len(options) > 2:
                best = 0
                for i, j in combinations((ranking[x[2]] for x in options), 2):
                    parts = self.groups(q, i, j)
                    if len(parts) != 2:
                        continue
                    (a, c), (b, _) = parts.items()
                    if c in self.base:
                        continue
                    gain = counts[min(c, m ^ c)] + (c in cache) + (a in cache) + (b in cache)
                    if gain > best:
                        best, sel, lo, hi = gain, c, b, a
            z = graph.mux(emit(sel), emit(hi), emit(lo))
            cache[q], cache[q ^ m] = z, z ^ 1
            return cache[t]

        return [emit(t) for t in self.funcs]


def rewrite(old, outs, k=7, fast=False, budget=32000):
    """Try shared factorizations against the original, accounting for live DAG
    reuse and arrival levels at all roots. Budget is in root/leaf pairs.
    """
    live = old.live(z for _, z in outs)
    g = Graph(old.n)
    mapped = {i: i * 2 for i in range(old.n + 1)}
    stats = Counter(input_ands=len(live))

    def ref(x):
        return mapped[x >> 1] ^ (x & 1)

    for leaves, roots in windows(old, live, outs, k):
        if budget <= 0 or stats["walked"] > 4 * len(live) + 4096:
            # Several cuts may overlap the same deep reconvergent cone.
            # Copy the rest in a single pass when the work cap is hit.
            stats["limited"] = 1
            for i in live:
                if i not in mapped:
                    x, y = old.edges[i]
                    mapped[i] = g.join(ref(x), ref(y))
            break
        stats["windows"] += 1
        if len(roots) > 1:
            stats["multi"] += 1
        order, funcs = cuts(old, leaves, roots)
        stats["walked"] += len(order)
        boundary = [mapped[x] for x in leaves]
        mark = len(g.edges)

        def original():
            # A node may be an interior node here and an exported root in
            # another window of this band. Never overwrite the port mapping
            # while trying a speculative copy of the interior.
            vals = dict(zip(leaves, boundary))
            for i in order:
                x, y = old.edges[i]
                vals[i] = g.join(vals[x >> 1] ^ (x & 1), vals[y >> 1] ^ (y & 1))
            return [vals[x] for x in roots]

        raw = original()
        if len(order) <= 2:
            mapped.update(zip(roots, raw))
            continue
        budget -= len(roots) * len(leaves)
        stats["tried"] += 1

        def price(values):
            nodes = len(g.edges) - mark
            levels = [g.depth[x >> 1] for x in values]
            high = max(levels)
            return (high, nodes, sum(levels)) if fast else (nodes, high, sum(levels))

        winner, best = "original", price(raw)
        original_cost = len(g.edges) - mark
        trial = Cofactors(len(leaves), funcs)
        for style in (["late", "share", "pair"] if fast else ["share", "pair"]):
            g.undo(mark)
            values = trial.build(g, boundary, style)
            score = price(values)
            if len(g.edges) - mark <= original_cost + max(2, original_cost // 5) and score < best:
                winner, best = style, score
        g.undo(mark)
        if winner == "original":
            mapped.update(zip(roots, original()))
        else:
            stats[winner] += 1
            mapped.update(zip(roots, trial.build(g, boundary, winner)))
    updated = [(p, ref(x)) for p, x in outs]
    stats["output_ands"] = len(g.live(x for _, x in updated))
    return g, updated, dict(stats)


def run(src: Path, d: Path, load: float):
    src, d = Path(src), Path(d)
    if src.stat().st_size > 24 * 1024 * 1024:
        raise Skip("window input size")
    head, inputs, outs, old = parse(src)
    if len(old.edges) > 95000 or not inputs or not outs:
        raise Skip("window graph size")
    results = {}
    for name, k, fast, relax, fan in [
        ("WinArea", 7, False, 160, 20),
        ("WinFast", 6, True, 103, 10),
    ]:
        start = time.monotonic()
        loc = d / name
        loc.mkdir(parents=True, exist_ok=True)
        g, values, stats = rewrite(old, outs, k, fast)
        with TemporaryDirectory(dir=loc) as tmp:
            work = Path(tmp)
            path = work / "reference_nand.v"
            write_native(path, head, inputs, values, g)
            if stats["output_ands"] or any(z > 1 and z & 1 for _, z in values):
                raw = remap(path, work / "raw.v", relax, 24, fan, 7, 0)
                packed = pack(work / "raw.v", work / "packed.v", 3)
                sized = size(work / "packed.v", work / "net.v", load)
            else:
                raw, packed = {}, {}
                sized = dict(area=0, unresolved=0, replaced=0)
                (work / "net.v").write_bytes(path.read_bytes())
            row = dict(
                source=str(src),
                kind="window",
                variant=name,
                style=name,
                support=k,
                load=load,
                stats=stats,
                raw=raw,
                packed=packed,
                sized=sized,
                seconds=time.monotonic() - start,
            )
            (work / "done.json").write_text(json.dumps(row))
            (work / "net.v").replace(loc / "net.v")
            (work / "done.json").replace(loc / "done.json")
            results[name] = row
    return results
