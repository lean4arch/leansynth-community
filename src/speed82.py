"""Critical-path acceleration with a bounded transient area increase.
Propagate loads, pin delays and slew over the full mapped DAG, including
multi-output cells and frozen buffers. Commits use exhaustive cut checks.
"""

from polish80 import CORNERS
from collections import Counter, defaultdict
from pathlib import Path
from functools import lru_cache
import json
import time
import re
from phasecut81 import Design, templates, columns
from pack75 import cell, pin, wire
from semantic80 import Skip
from size75 import load as lib, size
from timing82 import db
from bisect import bisect_right


def cidx(c):
    return bisect_right((2800, 7000, 17500, 42500, 105000), c)


def sidx(s):
    return 6 * bisect_right((65, 170, 445, 1075), s)


def graph_info(graph, load, slew):
    gates = lib()[0]
    caps, arcs = db()
    cap = [Counter() for _ in range(len(CORNERS))]
    edges = {}
    users = defaultdict(set)
    outs = set()
    for line in graph.lines:
        m = cell.match(line)
        if not m:
            if line.lstrip().startswith("assign ") and not line.lstrip().startswith(
                "assign " + wire
            ):
                for x in re.findall(wire + r"(\d+)", line):
                    outs.add(int(x))
                    for row in cap:
                        row[int(x)] += round(load * 1e6)
            continue
        k = m[1]
        a = {s: int(v) for s, v in pin.findall(m[2])}
        _, ins, ys = gates[k]
        for p in ins:
            for i in range(len(CORNERS)):
                cap[i][a[p]] += caps[i, k, p]
        for y in ys:
            z = a[y]
            edges[z] = k, tuple(a[p] for p in ins), y
            for p in ins:
                users[a[p]].add(z)
    pending = {z: sum(x in edges for x in set(q)) for z, (_, q, _) in edges.items()}
    order = [z for z, v in pending.items() if not v]
    for z in order:
        for u in sorted(users[z]):
            pending[u] -= 1
            if not pending[u]:
                order.append(u)
    assert len(order) == len(edges)
    paths = []
    for i in range(len(CORNERS)):
        arr = Counter()
        wave = defaultdict(lambda: sidx(round(slew * 1000)))
        delays = {}
        for z in order:
            k, q, y = edges[z]
            data = []
            r = 0
            for p, x in zip(gates[k][1], q):
                a = arcs.get((i, k, y, p))
                if a is None:
                    continue
                j = cidx(cap[i][z]) + wave[x]
                data.append((x, a[j]))
                r = max(r, a[j + 30])
            if not data:
                raise Skip("unpriced cell output")
            arr[z] = max(arr[x] + d for x, d in data)
            wave[z] = sidx(r)
            delays[z] = data
        # A disconnected spare pin on a multi-output cell is not an endpoint.
        tail = {x: 0 for x in outs}
        for z in reversed(order):
            if z not in tail:
                continue
            for x, d in delays[z]:
                tail[x] = max(tail.get(x, 0), tail[z] + d)
        paths.append((arr, tail, wave, cap[i], max((arr[x] for x in outs), default=0)))
    return paths


class Accelerate(Design):
    def advance(self, load, slew):
        self.inspect()
        if not self.nodes:
            return {}
        paths = graph_info(self, load, slew)
        corner = max(range(len(CORNERS)), key=lambda i: paths[i][4])
        arrivals, tails, wave, cap, peak = paths[corner]
        critical = lambda z: arrivals[z] + tails[z]
        schedule = sorted(
            (z for z in self.nodes if z in tails), key=lambda z: (-critical(z), -tails[z], z)
        )
        lookup = templates()
        caps, arcs = db()
        alts = lib()[3]
        stats = Counter(peak_ps=peak, accepted=0, saved=0)
        original = self.cost()
        budget = max(160000, round(original * 0.035))
        proposals = []

        @lru_cache(None)
        def drive(k):
            return tuple(
                u
                for u in alts.get(k, [k])
                if u in self.expr and self.pins[k] == self.pins[u] and self.expr[u] == self.expr[k]
            )[:3] or (k,)

        def predict(k, args, c, hidden=-1, t=0, w=0):
            high = rise = 0
            for p, x in zip(self.pins[k], args):
                a = arcs[corner, k, self.out[k], p]
                j = (w if x == hidden else wave[x]) + c
                high = max(high, (t if x == hidden else arrivals[x]) + a[j])
                rise = max(rise, a[j + 30])
            return high, sidx(rise)

        limit = min(3600, 180 + len(schedule) // 2)
        for z in schedule:
            if stats["visited"] >= limit or (peak and critical(z) < 0.81 * peak):
                break
            best = None

            def offer(plan, t, tag, price):
                nonlocal best
                gain = price - self.direct_cost(plan)
                dt = arrivals[z] - t
                if dt <= 0 or gain < -budget or (gain < 0 and dt < 8):
                    return
                score = dt / (1 + max(0, -gain) / 260000)
                if best is None or (score, gain) > best[:2]:
                    best = (score, gain, dt, tag, old, plan)

            c = cidx(cap[z])
            for old, leaves in self.cuts(z, 5):
                stats["visited"] += 1
                n = len(leaves)
                if n < 1 or n > 5:
                    continue
                topo = sorted(old, key=self.rank.get)
                truth = self.word(topo, leaves, z)
                price = sum(self.area[self.nodes[x][0]] for x in old)
                one = self.single.get((n, truth))
                if one:
                    args = tuple(leaves[j] for j in one[2])
                    for k in drive(one[1]):
                        offer({z: (k, args)}, predict(k, args, c)[0], "one", price)
                tmp = topo[-2]
                for _, _, top, terms, (_, _, gate, pins) in lookup.get((n, truth), ())[:24]:
                    lower = tuple(leaves[j] for j in pins)
                    upper = tuple(leaves[j] if j >= 0 else tmp for j in terms)
                    for k in drive(top)[: (3 if c > 0 else 1)]:
                        inlet = cidx(
                            sum(caps[corner, k, p] for p, x in zip(self.pins[k], upper) if x == tmp)
                        )
                        t, w = predict(gate, lower, inlet)
                        result = predict(k, upper, c, tmp, t, w)[0]
                        offer({tmp: (gate, lower), z: (k, upper)}, result, "two", price)
            if best:
                proposals.append((critical(z), best[0], z, best))
        taken, protect, deleted = set(), set(), set()
        for _, _, root, (_, gain, dt, kind, old, plan) in sorted(proposals, reverse=True):
            if old & taken or (gain < 0 and stats["spend"] - gain > budget):
                continue
            roots = (root,)
            interior = old - {root}
            sources = {x for _, args in plan.values() for x in args if x not in plan}
            if interior & protect or sources & deleted or interior & sources:
                continue
            # Independently verify the complete multi-root replacement. This
            # includes actual donor pins, even when their order differs.
            check = dict(plan)
            leaves = {a for z in old for a in self.nodes[z][1] if a not in old}
            if (sources - leaves) & taken:
                continue
            for x in sources - leaves:
                if x not in self.nodes or not set(self.nodes[x][1]) <= leaves:
                    raise ValueError("uncertified donor")
                check[x] = self.nodes[x]
            if len(leaves) > 10:
                raise ValueError("large verification cut")
            leaves = tuple(sorted(leaves))
            mask, vals = columns(len(leaves))
            outputs = dict(zip(leaves, vals))
            todo = set(check)
            while todo:
                ready = [z for z in todo if all(x in outputs for x in check[z][1])]
                if not ready:
                    raise ValueError("cyclic replacement")
                for z in ready:
                    k, args = check[z]
                    outputs[z] = self.table(self.expr[k], [outputs[x] for x in args]) & mask
                    todo.remove(z)
            topo = sorted(old, key=self.rank.get)
            if any(outputs[z] != self.word(topo, leaves, z) for z in roots):
                stats["rejected_" + kind] += 1
                continue
            taken.update(old)
            deleted.update(interior)
            protect.update(sources)
            for x in old:
                del self.nodes[x]
            self.nodes.update(plan)
            stats["accepted"] += 1
            stats[kind] += 1
            stats["saved"] += gain
            stats["spend"] += max(0, -gain)
            stats["growth_moves"] += int(gain < 0)
            stats["local_delta_ps"] += dt
        assert self.cost() == original - stats["saved"]
        self.inspect()
        return dict(stats)


def run(src, d, load):
    src, d = Path(src), Path(d)
    if src.stat().st_size > 24000000:
        raise Skip("mapped work limit")
    cfg = d.parents[2] / "timing/constraints.json"
    conf = json.loads(cfg.read_text()) if cfg.is_file() else {}
    slew = conf.get("constraints", conf).get("input_slew", 0.1)
    start = time.monotonic()
    results = {}
    current = src
    for step in range(2):
        design = Accelerate(current)
        if len(design.nodes) > 72000:
            raise Skip("mapped work limit")
        stats = design.advance(load, slew)
        if not stats.get("accepted"):
            break

        def emit(tag, graph, data):
            place = d / tag
            place.mkdir(exist_ok=True, parents=True)
            graph.write(place / "before.v")
            measured = size(place / "before.v", place / "net.v", load)
            row = dict(
                kind="speed82",
                stage=tag,
                source=str(current),
                stats=data,
                sized=measured,
                seconds=round(time.monotonic() - start, 4),
            )
            (place / "done.json").write_text(json.dumps(row))
            results[tag] = row
            return place / "net.v"

        current = emit("Fast" + str(step), design, stats)
        # Keep both endpoints. A temporary area increase may enable a better
        # neighboring cone to be covered during recovery.
        recovered = Design(current)
        rec = recovered.improve(6500, 4, 0)
        if rec["accepted"]:
            emit("Back" + str(step), recovered, rec)
    return results
