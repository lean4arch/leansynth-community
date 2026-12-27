"""V89 timing-driven path decomposition on physical cells.

Cut support is ordered by observed arrival. Try disjoint early/late factoring
in both polarities, or move late signals to a Shannon/unate join. Side taps
remain live. Every replacement is re-evaluated on the whole cut truth table.
Only the serialized, sized circuit is submitted to the ordinary search.
"""

from functools import lru_cache
from collections import Counter
from heapq import nlargest
from pathlib import Path
from tempfile import TemporaryDirectory
import math
import time
import json
from phasecut81 import Design, columns
from share86 import Shared
from size75 import size
from semantic80 import Skip
from timing84 import Incremental, _catalog, arc


# A tree leaf is an existing physical signal. Internal nodes are (gate,inputs).
def strip(word, args):
    """Remove vacuous variables in the same bit order as Liberty truth words."""
    for j in reversed(range(len(args))):
        width = 1 << j
        mask = columns(len(args))[1][j]
        if (word ^ (word << width)) & mask:
            continue
        block = (1 << width) - 1
        word = sum(
            ((word >> (i * 2 * width)) & block) << (i * width)
            for i in range(1 << (len(args) - 1 - j))
        )
        args = args[:j] + args[j + 1 :]
    return word, args


def trees(g, word, leaves):
    """One expensive late join at most per cut. Factor its side functions
    into cells without further duplicating logic. No don't-care assumptions.
    """

    def direct(f, args):
        if len(args) == 1 and f == 2:
            return args[0]
        rec = g.single.get((len(args), f))
        if rec:
            _, k, p = rec
            return k, tuple(args[j] for j in p)

    def factors(f, xs):
        # Assemble cells with 1..3 late inputs and a factored early input.
        n = len(xs)
        for j in range(min(n - 2, 3), 0, -1):
            d = 1 << (n - j)
            m = (1 << d) - 1
            rows = [(f >> (d * i)) & m for i in range(1 << j)]
            active = next((r for r in rows if r not in (0, m)), 0)
            if not active:
                continue
            for v in (active, m ^ active):
                code = {0: 0, m: 3, v: 2, m ^ v: 1}
                if not all(z in code for z in rows):
                    continue
                upper = sum(code[r] << (2 * i) for i, r in enumerate(rows))
                if (j + 1, upper) not in g.single:
                    continue
                lower = compact(v, xs[:-j])
                if lower is not None:
                    yield direct(upper, (lower,) + xs[-j:])

    @lru_cache(None)
    def compact(f, xs):
        f, xs = strip(f, xs)
        if not xs:
            return None
        a = direct(f, xs)
        if a is not None:
            return a
        return next(factors(f, xs), None)

    word, leaves = strip(word, leaves)
    if not leaves:
        return
    direct_tree = direct(word, leaves)
    if isinstance(direct_tree, tuple):
        yield "collapse", direct_tree
    if len(leaves) < 3:
        return
    for item in factors(word, leaves):
        yield "factor", item
    # Last variable is latest, hence the high bit of the minterm index.
    shift = 1 << (len(leaves) - 1)
    m = (1 << shift) - 1
    lo, hi = word & m, word >> shift
    x = leaves[-1]
    if lo in (0, m) or hi in (0, m):
        return
    a, b = compact(lo, leaves[:-1]), compact(hi, leaves[:-1])
    if a is None or b is None:
        return
    if lo & hi in (lo, hi):
        # a => b: a | (x & b) == b & (x | a).
        # b => a: b | (~x & a) == a & (~x | b).
        direction = lo & hi == lo
        for y in (0, 1):

            def f(i):
                u, v, t = (i & 1), (i >> 1) & 1, (i >> 2) & 1
                if not direction:
                    u, v, t = v, u, 1 - t
                return (u | (v & t)) if y == 0 else (v & (u | t))

            key = sum(f(i) << i for i in range(8))
            tree = direct(key, (a, b, x))
            if tree is not None:
                yield "unate", tree
    mux = direct(202, (a, b, x))
    if mux is not None:
        yield "shannon", mux


def exact(g, original, leaves, new, root):
    """Validate actual selected gates and input pins, including drive changes."""
    mask, bits = columns(len(leaves))
    values = dict(zip(leaves, bits))
    for z, (k, q) in new.items():
        if (
            z in values
            or k not in g.expr
            or len(q) != len(g.pins[k])
            or any(x not in values for x in q)
        ):
            return False
        values[z] = g.table(g.expr[k], [values[x] for x in q]) & mask
    return root in new and values[root] == g.word(original, leaves, root)


class Paths(Shared):
    def __init__(self, g, t, deadline):
        super().__init__(g, t, deadline)
        self.stats = Counter()
        self.quantum = min(v for v in g.area.values() if v)
        self.alts = {}
        self.events = []
        self.depth = {}

    def cones(self):
        """Walk late paths at multiple endpoints. Allow windows through taps."""
        t = self.t
        roots = {}
        for state in t.state:
            ends = nlargest(12, ((state[x][0], x) for x in t.out if x in state))
            for end, z in ends:
                if end < 0.84 * ends[0][0]:
                    break
                path = []
                while z in state:
                    path.append(z)
                    z = state[z][3]
                for i, z in enumerate(path):
                    if z not in self.base:
                        continue
                    chain = []
                    for x in path[i : i + 7]:
                        if x not in self.base:
                            break
                        chain.append(x)
                    if len(chain) < 2:
                        continue
                    # Relative urgency at this endpoint and delay span of the window.
                    cost = state[z][0] - state.get(state[chain[-1]][3], t.pi)[0]
                    key = tuple(chain)
                    score = cost / (1.0 + 0.2 * len(chain)) * (end / max(1, ends[0][0])) ** 4
                    roots[key] = max(score, roots.get(key, 0.0))
        self.stats["roots"] = len(roots)
        seen = set()
        for key in sorted(roots, key=lambda x: (-roots[x], x))[:180]:
            boundary = set()
            for j, z in enumerate(key):
                boundary.discard(z)
                boundary.update(self.base[z][1])
                if len(boundary) > 8:
                    break
                if j < 1 or len(boundary) < 2:
                    continue
                ids = key[: j + 1]
                if ids in seen:
                    continue
                seen.add(ids)
                order = tuple(reversed(ids))
                leaves = tuple(
                    sorted(boundary, key=lambda x: (max(s.get(x, t.pi)[0] for s in t.state), x))
                )
                yield roots[key], order, leaves

    def encode(self, tree, root):
        plan = {}
        memo = {}

        def build(node):
            if isinstance(node, int):
                return node
            if node in memo:
                return memo[node]
            k, inputs = node
            q = tuple(build(x) for x in inputs)
            z = root if node is tree else self.next_id + len(plan)
            memo[node] = z
            plan[z] = k, q
            return z

        assert build(tree) == root
        return plan

    def drops(self, order, plan):
        # Compute the removable fanin cone. Taps and frozen pin loads survive.
        used = {x for k, q in plan.values() for x in q}
        removed = {order[-1]}
        for z in reversed(order[:-1]):
            if z not in self.g.blocked and z not in used and self.t.users[z] <= removed:
                removed.add(z)
        return removed

    def price_plan(self, root, plan, removed):
        """Adjust upstream loads, then propagate each corner to the new root."""
        g, t = self.g, self.t
        worst = 0.0
        for i, state in enumerate(t.state):
            delta = {}
            for seq, sign in ((plan.values(), 1), ((self.base[z] for z in removed), -1)):
                for k, q in seq:
                    for p, x in zip(g.pins[k], q):
                        delta[x] = delta.get(x, 0) + sign * t.caps[i, k, p]
            local = {}

            def evaluate(z, k, q, y):
                at, sw = -(10**18), 0
                load = t.cap[i][z] + delta.get(z, 0)
                for pin, x in zip(t.lib[k][1], q):
                    if x in local:
                        a, s = local[x]
                    else:
                        a, _, s, _, _ = state.get(x, t.pi)
                    rec = arc(i, k, y, pin, s, load)
                    if not rec:
                        continue
                    at, sw = max(at, a + rec[0]), max(sw, rec[2])
                c, w = t.limits[i, k, y]
                if not sw or load > c or sw > w:
                    return False
                local[z] = at, sw
                return True

            for z in sorted((z for z in delta if z in t.edges and delta[z]), key=t.rank.get):
                if not evaluate(z, *t.edges[z]):
                    return None
            for z, (k, q) in plan.items():
                if not evaluate(z, k, q, g.out[k]):
                    return None
            at, sw = local[root]
            worst = max(worst, at + 0.16 * sw)
        return worst

    def options(self):
        g, t = self.g, self.t
        catalog = _catalog()
        known = set()
        for priority, order, leaves in self.cones():
            root = order[-1]
            before = max(s[root][0] + 0.16 * s[root][2] for s in t.state)
            self.stats["cuts"] += 1
            word = g.word(order, leaves, root)
            for kind, tree in trees(g, word, leaves):
                if self.stats["plans"] >= 1900:
                    return
                if (tree, root) in known:
                    continue
                known.add((tree, root))
                plan = self.encode(tree, root)
                removed = self.drops(order, plan)
                # Explore several drive strengths and input permutations on the join.
                k, q = plan[root]
                if k not in self.alts:
                    n = len(q)
                    mask, bits = columns(n)
                    key = n, g.table(g.expr[k], bits) & mask
                    avail = catalog[key]
                    self.alts[k] = list(
                        dict.fromkeys(
                            (b, p)
                            for _, b, p in (
                                avail[:2]
                                + avail[len(avail) // 2 : len(avail) // 2 + 1]
                                + avail[-1:]
                            )
                        )
                    )
                old_area = sum(g.area[self.base[z][0]] for z in removed)
                area = sum(g.area[b] for b, x in plan.values()) - g.area[k] - old_area
                self.stats[kind + "_offered"] += 1
                for cell, perm in self.alts[k]:
                    if self.stats["plans"] >= 1900:
                        return
                    plan[root] = (cell, tuple(q[j] for j in perm))
                    if len(plan) == 1 and plan[root] == self.base[root]:
                        continue
                    self.stats["plans"] += 1
                    price = self.price_plan(root, plan, removed)
                    if price is None or price >= before - 8:
                        continue
                    if not exact(g, order, leaves, plan, root):
                        raise ValueError("critical cut changed truth")
                    self.stats["verified"] += 1
                    delta = area + g.area[cell]
                    yield before - price, delta, kind, order, leaves, dict(plan), removed

    def batch(self, opts, tag):
        def rank(item):
            gain, delta, kind, order, leaves, plan, removed = item
            cost = delta / self.quantum
            value = gain
            if tag == "PathTight":
                value += max(0, -cost) * 9 - max(0, cost) * 35
            if tag == "PathLift":
                value += gain * 0.24 * (kind in ("shannon", "unate"))
            if tag == "PathFast":
                value -= max(0, cost) * 6
            return -value, delta, order

        footprint = set()
        support = set()
        delta = 0
        counts = Counter()
        changed = {}
        added = {}
        events = []
        cap = {
            "PathTight": 0,
            "PathFast": max(8 * self.quantum, self.t.start_area // 40),
            "PathLift": max(16 * self.quantum, self.t.start_area // 6),
        }[tag]
        for gain, area, kind, order, leaves, plan, removed in sorted(opts, key=rank):
            if (
                delta + area > cap
                or not footprint.isdisjoint(order)
                or not support.isdisjoint(removed)
            ):
                continue
            if any(x in changed for x in leaves):
                continue
            root = order[-1]
            if tag == "PathFast" and gain < max(14, area / self.quantum * 3):
                continue
            if tag == "PathLift" and gain < 22:
                continue
            remap = {z: z + len(added) for z in plan if z != root}
            for z in removed:
                if z != root:
                    changed[z] = None
            for z, (k, q) in plan.items():
                rec = k, tuple(remap.get(x, x) for x in q)
                if z == root:
                    changed[z] = rec
                else:
                    added[remap[z]] = rec
            delta += area
            footprint.update(order)
            support.update(leaves)
            counts[kind] += 1
            events.append(
                dict(
                    root=root,
                    length=len(order),
                    leaves=len(leaves),
                    kind=kind,
                    removed=len(removed),
                    inserted=len(plan),
                    gain_ps=round(gain, 3),
                )
            )
            if len(events) >= 72:
                break
        return changed, added, dict(counts), delta, events


def run(src: Path, d: Path, load: float, deadline: float):
    src, d = Path(src), Path(d)
    if src.stat().st_size > 28000000:
        raise Skip("critical path input limit")
    if not math.isfinite(load) or load < 0 or not math.isfinite(deadline):
        raise ValueError("invalid timing request")
    g = Design(src)
    if not g.nodes:
        return {}
    if len(g.nodes) > 112000:
        raise Skip("critical path node limit")
    start = time.monotonic()
    cfg = next(
        (
            p / "timing" / "constraints.json"
            for p in (d, *d.parents[:5])
            if (p / "timing" / "constraints.json").is_file()
        ),
        None,
    )
    conf = json.loads(cfg.read_text()) if cfg else {}
    timer = Incremental(g, load, conf.get("constraints", conf))
    engine = Paths(g, timer, deadline)
    opts = list(engine.options())
    if not opts:
        return {}
    result = {}
    seen = []
    for tag in ("PathFast", "PathTight", "PathLift"):
        changed, added, moves, delta, events = engine.batch(opts, tag)
        if not changed or (changed, added) in seen:
            continue
        seen.append((changed, added))
        folder = d / tag
        folder.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=folder) as tmp:
            path = Path(tmp) / "raw.v"
            engine.write(path, changed, added)
            sized = size(path, Path(tmp) / "net.v", load)
            if sized["unresolved"]:
                continue
            if tag == "PathTight" and delta + round((sized["area"] - sized["before"]) * 10000) > 0:
                continue
            (Path(tmp) / "net.v").replace(folder / "net.v")
        row = dict(
            kind="critical89",
            tag=tag,
            source=str(src),
            deadline=deadline,
            stats=dict(engine.stats),
            moves=moves,
            estimated_delta=delta / 10000,
            events=events,
            sized=sized,
            seconds=round(time.monotonic() - start, 4),
        )
        (folder / "done.json").write_text(json.dumps(row))
        result[tag] = row
    return result
