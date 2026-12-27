"""Exact two-level Liberty re-covering and paired-root factoring.

Each cut expands only private gates, leaving every externally used net intact.
The library of one- and two-cell circuits is indexed by complete truth words.
An existing gate outside the cut may supply the lower function. Alternatively,
two disjoint cuts may share a new lower gate if their support and phase match.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import time
from pack75 import tech, prefix, wire, cell, pin
from size75 import size
from semantic79 import Skip


@lru_cache(None)
def columns(n):
    mask = (1 << (1 << n)) - 1
    return mask, tuple((mask // ((1 << (1 << j)) + 1)) << (1 << j) for j in range(n))


@lru_cache(None)
def templates():
    """Generate all disjoint two-cell compositions up to five variables.
    Also allow one direct input to bypass the lower gate on cuts of size <=4.
    The upper connection -1 denotes the output of the lower gate.
    """
    area, expr, pins, single, out, table = tech()
    choices = defaultdict(list)
    for (n, f), (cost, gate, permutation) in sorted(single.items()):
        choices[n].append((f, cost, gate, permutation))
    patterns = defaultdict(dict)
    for n in range(2, 6):
        mask, cols = columns(n)
        for b in range(1, min(n, 4) + 1):
            for subset in combinations(range(n), b):
                free = tuple(x for x in range(n) if x not in subset)
                if len(free) > 3:
                    continue
                for h, small, gate, perm in choices[b]:
                    args = tuple(subset[x] for x in perm)
                    hidden = table(expr[gate], [cols[x] for x in args]) & mask
                    term = subset, h, gate, args
                    options = [free]
                    if n <= 4 and b >= 2 and len(free) < 3:
                        options.extend(free + (i,) for i in subset)
                    for bypass in options:
                        link = (-1,) + bypass
                        for _, big, top, order in choices[len(link)]:
                            upper = tuple(link[x] for x in order)
                            inputs = [hidden if i == -1 else cols[i] for i in upper]
                            f = table(expr[top], inputs) & mask
                            key = subset, h
                            item = (big + small, big, top, upper, term)
                            rows = patterns[n, f]
                            if key not in rows or item < rows[key]:
                                rows[key] = item
    return {key: tuple(sorted(rows.values())) for key, rows in patterns.items()}


class Design:
    def __init__(self, path):
        self.lines = Path(path).read_text().splitlines()
        area, expr, pins, single, out, table = tech()
        self.area, self.expr, self.single, self.table = area, expr, single, table
        self.pins, self.out = pins, out
        self.nodes = {}
        self.place = {}
        self.blocked = set()
        for j, line in enumerate(self.lines):
            m = cell.match(line)
            if not m:
                if line.strip().startswith(prefix):
                    raise Skip("unsupported mapped cell syntax")
                if line.strip().startswith("assign "):
                    self.blocked.update(map(int, re.findall(wire + r"(\d+)", line)))
                continue
            k = m[1]
            a = {s: int(v) for s, v in pin.findall(m[2])}
            if (
                k not in expr
                or not 1 <= len(pins[k]) <= 4
                or any(p in k for p in ("__buf", "__clk", "__dly", "lpflow", "__iso"))
            ):
                self.blocked.update(a.values())
                continue
            if set(a) != set(pins[k]) | {out[k]}:
                raise Skip("unsupported pin connection")
            z = a[out[k]]
            if z in self.nodes:
                raise ValueError("duplicate driver")
            self.nodes[z] = k, tuple(a[p] for p in pins[k])
            self.place[z] = j, line.split()[1].split("(")[0]

    def write(self, path):
        result = self.lines.copy()
        for z, (i, inst) in self.place.items():
            if z not in self.nodes:
                result[i] = ""
                continue
            k, inputs = self.nodes[z]
            pins = [(self.out[k], z), *zip(self.pins[k], inputs)]
            conn = ", ".join(f".{p}({wire}{x})" for p, x in pins)
            result[i] = f"  {k} {inst} ({conn});"
        Path(path).write_text("\n".join(s for s in result if s) + "\n")

    def inspect(self):
        fan = defaultdict(set)
        for z, (_, inputs) in self.nodes.items():
            for x in inputs:
                fan[x].add(z)
        pending = {z: sum(x in self.nodes for x in set(a)) for z, (_, a) in self.nodes.items()}
        order = [z for z in self.nodes if not pending[z]]
        level = Counter()
        existing = defaultdict(list)
        for z in order:
            k, args = self.nodes[z]
            level[z] = 1 + max(level[x] for x in args)
            for x in sorted(fan[z]):
                pending[x] -= 1
                if pending[x] == 0:
                    order.append(x)
            leaves = tuple(sorted(args))
            if len(set(leaves)) == len(leaves):
                word = self.word((z,), leaves, z)
                existing[leaves, word].append(z)
        if len(order) != len(self.nodes):
            raise ValueError("cyclic mapped netlist")
        self.fan, self.level, self.existing = fan, level, existing
        self.rank = {z: i for i, z in enumerate(order)}
        return order

    def word(self, order, leaves, root):
        mask, vec = columns(len(leaves))
        values = dict(zip(leaves, vec))
        for z in order:
            k, args = self.nodes[z]
            values[z] = self.table(self.expr[k], [values[x] for x in args]) & mask
        return values[root]

    def cuts(self, root, maxgates):
        """Enumerate small single-output cuts. A tapped or multi-use wire is a leaf."""
        work = [({root}, set(self.nodes[root][1]))]
        visited = {frozenset((root,))}
        for group, leaves in work:
            if len(group) >= maxgates:
                continue
            for x in sorted(leaves):
                if x not in self.nodes or x in self.blocked or not self.fan[x] <= group:
                    continue
                new = frozenset(group | {x})
                if new in visited:
                    continue
                visited.add(new)
                terms = (leaves - {x}) | set(self.nodes[x][1])
                if new & terms or len(terms) > 5:
                    continue
                work.append((new, terms))
                yield new, tuple(sorted(terms))
                if len(work) >= 14:
                    return

    def direct_cost(self, plan):
        return sum(self.area[k] for k, _ in plan.values())

    def cost(self):
        return self.direct_cost(self.nodes)

    def improve(self, limit=24000, maxgates=4, allowance=0):
        """Bound the pass by cut count, template count and donor count only.
        No wall-clock decision can alter the selected cover.
        """
        recipes = templates()
        start = time.monotonic()
        order = self.inspect()
        stats = Counter(visited=0, accepted=0, saved=0)
        offers, proposals = {}, {}
        original = self.cost()

        def consider(kind, old, roots, plan, gain):
            if gain <= 0:
                return
            key = roots
            if key not in proposals or proposals[key][0] < gain:
                proposals[key] = gain, kind, old, plan

        # Observe the immutable snapshot for this round. The best replacement
        # per root or pair is committed only if all prerequisites still hold.
        for root in order:
            if stats["visited"] >= limit:
                stats["bounded"] = 1
                break
            cap = self.level[root] + allowance
            for old, leaves in self.cuts(root, maxgates):
                if stats["visited"] >= limit:
                    stats["bounded"] = 1
                    break
                n = len(leaves)
                if n < 1 or n > 5:
                    continue
                stats["visited"] += 1
                topology = tuple(sorted(old, key=self.rank.get))
                truth = self.word(topology, leaves, root)
                price = sum(self.area[self.nodes[x][0]] for x in old)
                match = self.single.get((n, truth))
                if match and match[0] < price:
                    cost, k, perm = match
                    consider(
                        "single",
                        old,
                        (root,),
                        {root: (k, tuple(leaves[j] for j in perm))},
                        price - cost,
                    )
                options = recipes.get((n, truth), ())
                if not options:
                    continue
                tmp = topology[-2]
                for total, upper, top, terms, (subset, h, gate, pins) in options[:20]:
                    if upper >= price:
                        continue
                    support = tuple(leaves[i] for i in subset)
                    key = support, h
                    low = (gate, tuple(leaves[j] for j in pins))
                    rest = tuple(leaves[j] for j in terms if j >= 0)
                    if any(self.level[x] >= cap for x in rest):
                        continue

                    def bind(obj):
                        return top, tuple(leaves[i] if i >= 0 else obj for i in terms)

                    # Reuse an already paid-for lower function. Rank protects
                    # against cycles and the fanout cap bounds local disruption.
                    for donor in self.existing.get(key, ())[:16]:
                        if (
                            donor not in old
                            and donor not in leaves
                            and self.rank[donor] < self.rank[root]
                            and len(self.fan[donor]) < 10
                            and self.level[donor] < cap
                        ):
                            consider("reuse", old, (root,), {root: bind(donor)}, price - upper)
                            break
                    if max(self.level[x] for x in support) + 2 > cap:
                        continue
                    if total < price:
                        consider("pair", old, (root,), {tmp: low, root: bind(tmp)}, price - total)
                    # A standalone re-cover can lose area yet two roots may
                    # jointly profit by sharing one paid-for intermediate.
                    previous = offers.get(key)
                    if previous and previous[1] != root and old.isdisjoint(previous[2]):
                        credit, other, others, template = previous
                        gain = credit + price - total
                        if gain > 0:
                            typ, args = template
                            committed = typ, tuple(tmp if a < 0 else a for a in args)
                            plan = {tmp: low, root: bind(tmp), other: committed}
                            consider("shared", old | others, (other, root), plan, gain)
                    if previous is None or price - upper > previous[0]:
                        offers[key] = price - upper, root, old, bind(-1)
        taken, protect, deleted = set(), set(), set()
        for roots, (gain, kind, old, plan) in sorted(
            proposals.items(), key=lambda t: (-t[1][0], len(t[0]), t[0])
        ):
            if taken.intersection(old):
                continue
            interior = old - set(roots)
            sources = {a for _, args in plan.values() for a in args if a not in plan}
            if interior.intersection(protect) or sources.intersection(deleted):
                continue
            if sources.intersection(interior):
                raise ValueError("internal input")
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
        if self.cost() != original - stats["saved"]:
            raise ValueError("marginal area accounting")
        self.inspect()
        stats["seconds"] = round(time.monotonic() - start, 6)
        return dict(stats)


def run(src: Path, d: Path, load: float):
    started = time.monotonic()
    src, d = Path(src), Path(d)
    if src.stat().st_size > int(os.getenv("LS81_RECUT_BYTES", "24000000")):
        raise Skip("recut source bound")
    graph = Design(src)
    if len(graph.nodes) > int(os.getenv("LS81_RECUT_MAX", "72000")):
        raise Skip("recut graph bound")
    if not graph.nodes:
        return {}
    history = []
    before = graph.cost()
    results = {}
    for name, slack, gates in (("Recut", 0, 4), ("RecutPlus", 1, 5)):
        stats = graph.improve(
            limit=int(os.getenv("LS81_RECUT_TRIALS", "25000")), maxgates=gates, allowance=slack
        )
        history.append(stats)
        if not stats["accepted"]:
            continue
        dest = d / name
        dest.mkdir(exist_ok=True, parents=True)
        with TemporaryDirectory(dir=dest) as tmp:
            work = Path(tmp)
            graph.write(work / "raw.v")
            sized = size(work / "raw.v", work / "net.v", load)
            row = dict(
                kind="phasecut81",
                variant=name,
                source=str(src),
                load=load,
                passes=history.copy(),
                estimated_saved=(before - graph.cost()) / 10000,
                sized=sized,
                seconds=round(time.monotonic() - started, 6),
            )
            (work / "done.json").write_text(json.dumps(row, indent=2) + "\n")
            (work / "net.v").replace(dest / "net.v")
            (work / "done.json").replace(dest / "done.json")
            results[name] = row
    return results
