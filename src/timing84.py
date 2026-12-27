"""Transactional path repair on the mapped combinational DAG.

All proposed rewrites preserve the entire truth function of a private cut.
MCMM screening uses rise/fall envelopes and integer ps. The enclosing search
re-reads every serialized candidate with the ordinary V82 timing engine.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from heapq import heappop, heappush, nlargest
from itertools import permutations
from pathlib import Path
import json
import re
import time
from pack75 import cell, pin, wire
from phasecut81 import Design, columns, templates
from polish80 import CACHE, CORNERS, prepare
from semantic80 import Skip
from size75 import load as library, size


def _matrix(v):
    m, n = int(next(v)), int(next(v))
    a = [float(next(v)) * 1000 for _ in range(m)]
    b = [float(next(v)) * 1e6 for _ in range(n)]
    w = [float(next(v)) * 1000 for _ in range(m * n)]
    return a, b, w


@lru_cache(None)
def tables():
    prepare()
    caps, limits, arcs = {}, {}, defaultdict(list)
    for i, c in enumerate(CORNERS):
        for line in (CACHE / (c + ".libdata")).read_text().splitlines():
            w = line.split()
            if not w:
                continue
            if w[0] == "C" and len(w) == 5:
                k = w[1]
            elif len(w) > 1 and w[1] == "input":
                caps[i, k, w[0]] = round(max(float(w[3]), float(w[4])) * 1e6)
            elif len(w) > 1 and w[1] == "output":
                limits[i, k, w[0]] = (round(float(w[5]) * 1e6), round(float(w[6]) * 1000))
            elif line.startswith("A 0 "):
                vals = iter(w[5:])
                arcs[i, k, w[2], w[3]].append(tuple(_matrix(vals) for _ in range(4)))
    return caps, limits, dict(arcs)


def _price(matrix, s, c):
    x, y, f = matrix
    i = max(0, min(len(x) - 2, bisect_right(x, s) - 1))
    j = max(0, min(len(y) - 2, bisect_right(y, c) - 1))
    n = len(y)
    u = (s - x[i]) / (x[i + 1] - x[i])
    v = (c - y[j]) / (y[j + 1] - y[j])
    a = i * n + j
    l = f[a] + v * (f[a + 1] - f[a])
    h = f[a + n] + v * (f[a + n + 1] - f[a + n])
    return round(l + u * (h - l))


@lru_cache(131072)
def arc(i, k, y, p, s, c):
    rows = tables()[2].get((i, k, y, p))
    if not rows:
        return None
    late = early = slew = None
    for row in rows:
        r, f, sr, sf = (_price(g, s, c) for g in row)
        late = max(r, f) if late is None else max(late, r, f)
        early = min(r, f) if early is None else min(early, r, f)
        slew = max(sr, sf) if slew is None else max(slew, sr, sf)
    return late, early, max(1, slew)


def _signatures(g):
    """Cache exact matches of a single gate, including alternate pin bindings."""
    result = defaultdict(list)
    for k in sorted(g.expr):
        pins = g.pins[k]
        if not 1 <= len(pins) <= 4 or any(
            x in k for x in ("__buf", "__clk", "__dly", "lpflow", "__iso", "probe", "delay")
        ):
            continue
        n = len(pins)
        mask, bits = columns(n)
        for order in permutations(range(n)):
            truth = g.table(g.expr[k], [bits[j] for j in order]) & mask
            result[n, truth].append((g.area[k], k, order))
    return {k: sorted(v) for k, v in result.items()}


@lru_cache(None)
def _catalog():
    from pack75 import tech

    area, expr, pins, _, _, table = tech()
    from types import SimpleNamespace

    return _signatures(SimpleNamespace(area=area, expr=expr, pins=pins, table=table))


class Incremental:
    """Fixed topological ranks simplify undo. Users include frozen cells."""

    def __init__(self, g, load, conf):
        self.g = g
        self.caps, self.limits, self.arcs = tables()
        self.lib = library()[0]
        self.stats = Counter()
        self.start_area = self.area = g.cost()
        self.headroom = max(160000, self.area * 35 // 1000)
        self.pi = (0, 0, round(conf.get("input_slew", 0.1) * 1000), None, 0)
        self.min_hold = round(
            1000 * (conf.get("hold", 0.05) - conf.get("in_min", 0) - conf.get("out_min", 0))
        )
        self.edges = {}
        self.users = defaultdict(set)
        self.cap = [Counter() for _ in CORNERS]
        self.out = set()
        self.state = [{} for _ in CORNERS]
        self.drc = 0
        g.inspect()
        for line in g.lines:
            m = cell.match(line)
            if not m:
                s = line.lstrip()
                if s.startswith("assign ") and not s.startswith("assign " + wire):
                    for x in re.findall(wire + r"(\d+)", line):
                        self.out.add(int(x))
                        for c in self.cap:
                            c[int(x)] += round(float(load) * 1e6)
                continue
            k = m[1]
            a = {p: int(x) for p, x in pin.findall(m[2])}
            _, inputs, outputs = self.lib[k]
            if set(a) != set(inputs) | set(outputs):
                raise Skip("incomplete mapped cell")
            q = tuple(a[p] for p in inputs)
            # Single input capacitance for both outputs of an HA/FA.
            self._charge(k, q, 1)
            for y in outputs:
                z = a[y]
                if z in self.edges:
                    raise ValueError("duplicate driver")
                self.edges[z] = k, q, y
                for x in q:
                    self.users[x].add(z)
        if not self.out:
            raise Skip("no mapped endpoints")
        degree = {z: sum(x in self.edges for x in set(q)) for z, (_, q, _) in self.edges.items()}
        order = [x for x in degree if not degree[x]]
        for z in order:
            for u in sorted(self.users[z]):
                degree[u] -= 1
                if degree[u] == 0:
                    order.append(u)
        if len(order) != len(degree):
            raise ValueError("non-DAG")
        self.order = order
        self.rank = {z: i for i, z in enumerate(order)}
        for i in range(len(self.state)):
            for z in order:
                v = self.evaluate(i, z)
                self.state[i][z] = v
                self.drc += v[4]
        self.score = self.metric()

    def _charge(self, k, q, sign):
        for i in range(len(self.cap)):
            for p, x in zip(self.lib[k][1], q):
                self.cap[i][x] += sign * self.caps[i, k, p]

    def evaluate(self, i, z):
        k, q, y = self.edges[z]
        c = self.cap[i][z]
        latest, first, wave, parent = -(10**18), 10**18, 0, None
        for p, x in zip(self.lib[k][1], q):
            a, b, s, _, _ = self.state[i].get(x, self.pi)
            v = arc(i, k, y, p, s, c)
            if v is None:
                continue
            high, low, rise = v
            if a + high > latest:
                latest, parent = a + high, x
            first = min(first, b + low)
            wave = max(wave, rise)
        if parent is None:
            raise Skip("unpriced output")
        cap_bound, slew_bound = self.limits[i, k, y]
        bad = int(c > cap_bound) + int(wave > slew_bound)
        return latest, first, wave, parent, bad

    def metric(self):
        late, hold = [], 10**18
        for state in self.state:
            for z in self.out:
                v = state.get(z, self.pi)
                late.append(v[0])
                hold = min(hold, v[1])
        return (
            self.drc,
            max(0, self.min_hold - hold),
            max(late),
            sum(nlargest(12, late)),
            self.area,
        )

    def critical(self):
        """Use multiple endpoints in each corner. Prefer slow arcs and steep slews."""
        priorities = {}
        for state in self.state:
            ends = nlargest(6, ((state[z][0], z) for z in self.out if z in state))
            for t, z in ends:
                if t * 100 < ends[0][0] * 88:
                    continue
                while z in state:
                    high, _, s, x, _ = state[z]
                    if z in self.g.nodes:
                        dt = high - state.get(x, self.pi)[0]
                        priorities[z] = max(priorities.get(z, 0), dt * 8 + s)
                    z = x
        return sorted(priorities, key=lambda z: (-priorities[z], z))

    def bind(self, plan):
        dirty = set(plan)
        for z, (k, q) in plan.items():
            prev, args, _ = self.edges[z]
            self._charge(prev, args, -1)
            self._charge(k, q, 1)
            self.area += self.g.area[k] - self.g.area[prev]
            for x in set(args) - set(q):
                self.users[x].remove(z)
            for x in set(q) - set(args):
                self.users[x].add(z)
            dirty.update(args)
            dirty.update(q)
            self.edges[z] = k, q, self.g.out[k]
            self.g.nodes[z] = k, q
        return dirty

    def transact(self, plan):
        """Update charges, then only changed fanout cones. Roll back rejected moves."""
        if self.stats["trials"] >= 112 or self.stats["visits"] >= 44000:
            return False
        before = {z: self.g.nodes[z] for z in plan}
        assert all(self.rank.get(x, -1) < self.rank[z] for z, (_, q) in plan.items() for x in q)
        dirty = self.bind(plan)
        self.stats["trials"] += 1
        saved = {}
        try:
            ok = self.area <= self.start_area + self.headroom
            queue = []
            for z in dirty:
                if z in self.rank:
                    heappush(queue, self.rank[z])
            while queue and ok:
                z = self.order[heappop(queue)]
                self.stats["visits"] += 1
                if self.stats["visits"] > 44000 or len(saved) >= 3500:
                    ok = False
                    self.stats["bounded"] += 1
                    break
                changed = False
                for i in range(len(self.state)):
                    prev = self.state[i][z]
                    cur = self.evaluate(i, z)
                    if cur != prev:
                        saved[i, z] = prev
                        self.state[i][z] = cur
                        self.drc += cur[4] - prev[4]
                        changed |= cur[:3] != prev[:3]
                if changed:
                    for x in self.users[z]:
                        if x not in dirty:
                            dirty.add(x)
                            heappush(queue, self.rank[x])
            if ok:
                nxt = self.metric()
                if nxt < self.score and nxt[0] <= self.score[0] and nxt[1] <= self.score[1]:
                    self.score = nxt
                    self.stats["committed"] += 1
                    return True
        except Skip:
            self.stats["unsupported"] += 1
        self.bind(before)
        for (i, z), v in saved.items():
            self.state[i][z] = v
        self.drc = self.score[0]
        self.stats["rollback"] += 1
        return False

    def valid(self, root, plan):
        """Check the actual old and new ordered pin assignments exhaustively."""
        g = self.g
        if root not in plan or not plan.keys() <= g.nodes.keys():
            return False
        for z in plan:
            if z != root and (z in g.blocked or self.users[z] - plan.keys()):
                return False
        leaves = tuple(sorted({x for z in plan for x in g.nodes[z][1] if x not in plan}))
        if not 1 <= len(leaves) <= 5:
            return False
        mask, cols = columns(len(leaves))
        vals = dict(zip(leaves, cols))
        order = sorted(plan, key=self.rank.get)
        for z in order:
            k, q = plan[z]
            if k not in g.expr or len(q) != len(g.pins[k]):
                return False
            if any(x not in vals or self.rank.get(x, -1) >= self.rank[z] for x in q):
                return False
            vals[z] = g.table(g.expr[k], [vals[x] for x in q]) & mask
        return vals[root] == g.word(order, leaves, root)

    def alternatives(self, z):
        g = self.g
        oldk, inputs = g.nodes[z]
        leaves = tuple(sorted(set(inputs)))
        n = len(leaves)
        if not 1 <= n <= 4:
            return
        word = g.word([z], leaves, z)
        matches = _catalog().get((n, word), ())
        for _, k, perm in matches:
            args = tuple(leaves[x] for x in perm)
            if (k, args) != g.nodes[z]:
                yield {z: (k, args)}
        if len(leaves) != len(inputs):
            return
        # Private two-cell cuts. Retain both physical wire IDs to avoid
        # introducing dangling drivers or changing the graph's ordinal map.
        for low in leaves:
            if low not in g.nodes or low in g.blocked or self.users[low] != {z}:
                continue
            q = g.nodes[low][1]
            support = tuple(sorted((set(leaves) - {low}) | set(q)))
            if len(support) > 5:
                continue
            target = g.word([low, z], support, z)
            for _, _, upper, terms, (_, _, lower, indices) in templates().get(
                (len(support), target), ()
            )[:9]:
                upper_args = tuple(low if j < 0 else support[j] for j in terms)
                lower_args = tuple(support[j] for j in indices)
                if any(self.rank.get(x, -1) >= self.rank[low] for x in lower_args):
                    continue
                plan = {low: (lower, lower_args), z: (upper, upper_args)}
                if g.nodes[low] != plan[low] or g.nodes[z] != plan[z]:
                    yield plan

    def offers(self, z, area_only):
        """Select local proposals, keeping distinct physical alternatives.
        This first ranking never decides acceptance.
        """
        old = self.g.nodes[z]
        ranked = []
        corner = max(range(len(self.state)), key=lambda i: self.state[i][z][0])
        state = self.state[corner]
        for plan in self.alternatives(z):
            price = sum(
                self.g.area[k] - self.g.area[self.g.nodes[x][0]] for x, (k, q) in plan.items()
            )
            if area_only and price >= 0:
                continue
            if self.area + price > self.start_area + self.headroom:
                continue
            trial = {}
            ok = True
            for v, (k, args) in plan.items():
                t, w = -(10**18), 0
                c = self.cap[corner][v]
                if v != z:
                    up, uq = plan[z]
                    c = sum(self.caps[corner, up, p] for p, a in zip(self.g.pins[up], uq) if a == v)
                for p, a in zip(self.g.pins[k], args):
                    at, _, s, _, _ = trial.get(a, state.get(a, self.pi))
                    val = arc(corner, k, self.g.out[k], p, s, c)
                    if val is None:
                        ok = False
                        break
                    t, w = max(t, at + val[0]), max(w, val[2])
                if not ok:
                    break
                trial[v] = (t, 0, w, None, 0)
            if not ok:
                continue
            dt = state[z][0] - t
            dw = state[z][2] - w
            score = -price if area_only else 8 * dt + dw - price // 800
            if score > 0:
                ranked.append((score, price, plan))
        ranked.sort(key=lambda p: (-p[0], p[1]))
        for score, price, plan in ranked[:4]:
            if self.valid(z, plan):
                yield plan

    def batch(self, items):
        # An untouched cut boundary remains functionally valid even if its
        # input load changed. The timing update re-evaluates that load.
        if not items:
            return
        merged = {v: p for _, plan in items for v, p in plan.items()}
        if self.transact(merged):
            self.stats["moves"] += len(items)
            return
        if len(items) > 1:
            # Retry at individual granularity. Revalidate after each commit.
            for z, plan in items:
                if self.valid(z, plan) and self.transact(plan):
                    self.stats["moves"] += 1

    def optimize(self, area_only=False):
        if area_only:
            # A slack-directed cleanup. Prioritize expensive, low-fanout
            # non-critical cells, regardless of circuit identity.
            critical = set(self.critical())

            def rank(z):
                k, _ = self.g.nodes[z]
                return z in critical, -self.g.area[k], len(self.users[z]), z

            order = sorted(self.g.nodes, key=rank)[:180]
        else:
            order = self.critical()[:110]
        items, taken = [], set()
        for z in order:
            if self.stats["trials"] >= (112 if area_only else 80) or self.stats["visits"] >= 44000:
                break
            if z in taken:
                continue
            for plan in self.offers(z, area_only):
                support = set(plan) | {x for _, q in plan.values() for x in q}
                if not taken.isdisjoint(support):
                    continue
                items.append((z, plan))
                taken.update(support)
                break
            if len(items) == 3:
                self.batch(items)
                items, taken = [], set()
        self.batch(items)
        if self.g.cost() != self.area:
            raise ValueError("inconsistent area")
        self.g.inspect()


def run(src, d, load):
    src, d = Path(src), Path(d)
    if src.stat().st_size > 24000000:
        raise Skip("mapped work limit")
    cfg = d.parents[2] / "timing/constraints.json"
    conf = json.loads(cfg.read_text()) if cfg.is_file() else {}
    conf = conf.get("constraints", conf)
    start = time.monotonic()
    g = Design(src)
    if len(g.nodes) > 72000:
        raise Skip("mapped work limit")
    if not g.nodes:
        return {}
    timer = Incremental(g, load, conf)
    base = timer.score
    last = 0
    results = {}
    for label, cleanup in [("Step", False), ("Trim", True)]:
        timer.optimize(cleanup)
        if timer.stats["committed"] == last:
            continue
        last = timer.stats["committed"]
        place = d / label
        place.mkdir(exist_ok=True, parents=True)
        g.write(place / "before.v")
        measured = size(place / "before.v", place / "net.v", load)
        row = dict(
            kind="timing84",
            stage=label,
            source=str(src),
            stats=dict(timer.stats),
            before=base,
            estimated=timer.score,
            sized=measured,
            seconds=round(time.monotonic() - start, 4),
        )
        (place / "done.json").write_text(json.dumps(row))
        results[label] = row
    return results
