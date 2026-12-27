"""Exact observability-aware local resynthesis of combinational NAND images.

A window exports *every* edge leaving its transitive fanout and every tapped
primary output. Toggle the target in a bit-parallel simulation of all cut
assignments. An edit may differ only where no exported value depends on it.
Commit one edit at a time, updating fanout before looking for the next one.
No patterns from other designs, observed vectors, or external tools are used.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import math
import os
import time
import window80 as w


class Network:
    def __init__(self, graph, outs):
        self.n = graph.n
        self.edges = graph.edges.copy()
        self.depth = graph.depth.copy()
        self.invert = bytearray(len(self.edges))
        self.users = [set() for _ in self.edges]
        self.outs = outs
        self.live = graph.live(z for _, z in outs)
        for i in self.live:
            for lit in self.edges[i]:
                self.users[lit >> 1].add(i)
        for _, x in outs:
            self.users[x >> 1].add(0)  # zero is an external sink, not a node
        self.stats = Counter(input_ands=len(self.live))

    def window(self, root, k, reach, span):
        """Select downstream logic and a shared independent-variable cut."""
        cone = {root}
        work = [root]
        for _ in range(reach):
            more = set()
            for i in work:
                fan = self.users[i]
                if 0 not in fan and len(fan) <= 4:
                    more.update(fan)
            more.difference_update(cone)
            if not more or len(cone) + len(more) > 13:
                break
            trial = cone | more
            if len({t >> 1 for i in trial for t in self.edges[i]} - trial - {0}) > k:
                break
            cone, work = trial, sorted(more)
        # A node feeding a side branch outside the window is itself an
        # observable root. Re-entry of that branch cannot hide a change.
        exports = [i for i in cone if not self.users[i].issubset(cone)]
        leaves = {x >> 1 for i in cone for x in self.edges[i]} - cone - {0}
        expanded = set()
        for _ in range(span):
            best = None
            for j in leaves:
                if not self.n < j < root:
                    continue
                a, b = self.edges[j]
                add = {a >> 1, b >> 1} - leaves - expanded - {0}
                if len(add) + len(leaves) > k + 1:
                    continue
                key = (len(add), len(self.users[j]), -self.depth[j], j)
                if best is None or key < best[0]:
                    best = key, j, add
            if best is None:
                break
            _, j, add = best
            leaves.remove(j)
            leaves.update(add)
            expanded.add(j)
        return sorted(leaves), sorted(expanded), sorted(cone), exports

    def simulate(self, i, env, mask):
        a, b = self.edges[i]
        x = env[a >> 1] ^ (mask if a & 1 else 0)
        y = env[b >> 1] ^ (mask if b & 1 else 0)
        return (x & y) ^ (mask if self.invert[i] else 0)

    def divisors(self, root, k, reach, span, sides):
        leaves, prefix, cone, roots = self.window(root, k, reach, span)
        mask, columns = w.columns(len(leaves))
        val = dict(zip(leaves, columns))
        val[0] = 0
        for i in prefix:
            val[i] = self.simulate(i, val, mask)
        # Earlier side divisors are legitimate only if every input is
        # already known from the same cut and the divisor is still live.
        if sides:
            extra = set()
            for i in prefix + leaves:
                if i < root and len(self.users[i]) <= 12:
                    extra.update(j for j in self.users[i] if 0 < j < root and j not in val)
            for i in sorted(extra)[:28]:
                a, b = self.edges[i]
                if a >> 1 in val and b >> 1 in val:
                    val[i] = self.simulate(i, val, mask)
        normal = self.simulate(root, val, mask)
        val[root] = normal
        if root in roots:
            return mask, mask, val
        alt = val.copy()
        alt[root] ^= mask
        for i in cone:
            if i != root:
                val[i] = self.simulate(i, val, mask)
                alt[i] = self.simulate(i, alt, mask)
        if not roots:
            raise ValueError("unobserved live window")
        care = 0
        for x in roots:
            care |= val[x] ^ alt[x]
        self.stats["multi_exit"] += int(len(roots) > 1)
        self.stats["odc_windows"] += int(care != mask)
        return mask, care, val

    def savings(self, root, a, b):
        """Count actually released live ANDs; protect both replacement arcs."""
        protect = {a >> 1, b >> 1}
        gone = {root}
        pending = [root]
        gain = int(b == 1)
        while pending:
            for x in self.edges[pending.pop()]:
                j = x >> 1
                if j <= self.n or j in gone or j in protect:
                    continue
                if self.users[j].issubset(gone):
                    gone.add(j)
                    pending.append(j)
                    gain += int(self.edges[j][1] != 1)
                    if len(gone) >= 48:
                        return gain
        return gain

    def replace(self, root, a, b, neg, depth):
        old = {x >> 1 for x in self.edges[root]}
        new = {a >> 1, b >> 1}
        for j in new:
            self.users[j].add(root)
        drop = [(j, root) for j in old - new]
        while drop:
            j, parent = drop.pop()
            self.users[j].remove(parent)
            if not self.users[j] and j > self.n:
                drop.extend((v, j) for v in {x >> 1 for x in self.edges[j]})
        self.edges[root] = a, b
        self.invert[root] = neg
        self.depth[root] = depth

    def local(self, root, k, reach, span, sides):
        level = self.depth
        left, right = self.edges[root]
        level[root] = 1 + max(level[left >> 1], level[right >> 1])
        mask, care, values = self.divisors(root, k, reach, span, sides)
        target = values[root] & care
        # Compare both phases, including constants. Sort only IDs to make
        # the choice independent of set iteration and process hash seeds.
        lit = {2 * j: t for j, t in values.items() if j < root}
        lit.update({x ^ 1: t ^ mask for x, t in list(lit.items())})
        best = None

        def consider(a, b, neg):
            nonlocal best
            depth = max(level[a >> 1], level[b >> 1]) + int(b != 1)
            if depth > level[root] + int(sides):
                return
            saving = self.savings(root, a, b)
            if saving <= 0 and depth >= level[root]:
                return
            proposal = (-saving, depth, int(b != 1), a, b, neg)
            if best is None or proposal < best:
                best = proposal

        for x, t in lit.items():
            if t & care == target:
                consider(x, 1, 0)
        # For an AND to cover a requested function, every selected
        # literal must contain its entire on-set. Apply this test to the
        # complementary phase as well to cover NAND and OR forms.
        if best is None and (
            len(self.users[left >> 1]) == 1 or len(self.users[right >> 1]) == 1 or sides
        ):
            for neg, need in enumerate((target, target ^ care)):
                candidates = [
                    (x, t & care) for x, t in lit.items() if x >= 2 and (t & need) == need
                ]
                for (a, p), (b, q) in combinations(candidates, 2):
                    if p & q == need and a >> 1 != b >> 1:
                        consider(a, b, neg)
        if best is not None:
            cost, depth, _, a, b, neg = best
            value = (lit[a] & lit[b]) ^ (mask if neg else 0)
            mismatch = value ^ values[root]
            if mismatch & care or max(a >> 1, b >> 1) >= root:
                raise ValueError("invalid local replacement")
            self.replace(root, a, b, neg, depth)
            self.stats["changed"] += 1
            self.stats["odc_changes"] += int(mismatch != 0)
            self.stats["wires" if b == 1 else "pairs"] += 1
            self.stats["removed"] -= cost

    def compact(self):
        graph = w.Graph(self.n)
        mapped = [0] * len(self.edges)
        for i in range(1, self.n + 1):
            mapped[i] = i << 1

        def tr(x):
            return mapped[x >> 1] ^ (x & 1)

        for i in self.live:
            if self.users[i]:
                x, y = self.edges[i]
                mapped[i] = graph.join(tr(x), tr(y)) ^ self.invert[i]
        outs = [(name, tr(x)) for name, x in self.outs]
        self.stats["output_ands"] = len(graph.live(x for _, x in outs))
        self.stats["depth_after"] = max((graph.depth[z >> 1] for _, z in outs), default=0)
        return graph, outs, dict(self.stats)


def rewrite(graph, outs, k=8, reach=2, span=9, sides=True, budget=40000, seconds=0):
    """Return (Graph, named output literals, counters). Zero seconds disables timer."""
    if not 2 <= k <= 12 or reach < 0 or span < 0 or budget < 0:
        raise ValueError("invalid cut or effort")
    start = time.monotonic()
    net = Network(graph, outs)
    net.stats["depth_before"] = max((graph.depth[z >> 1] for _, z in outs), default=0)
    if len(net.live) > budget:
        net.stats["bounded"] = 1
        # Spread the deterministic work budget across the entire design.
        sample = {net.live[j * len(net.live) // budget] for j in range(budget)}
    else:
        sample = None
    for i in net.live:
        if not net.users[i] or (sample is not None and i not in sample):
            continue
        if seconds and net.stats["tried"] % 128 == 0 and time.monotonic() - start >= seconds:
            net.stats["timeout"] = 1
            break
        net.stats["tried"] += 1
        net.local(i, k, reach, span, sides)
    return net.compact()


def parse(src):
    """Accept the native NAND text format independent of the file name."""
    with src.open() as stream:
        header = stream.readline().split()
        if len(header) != 3 or not all(x.isdigit() for x in header):
            return w.parse(src)
        n, m, total = map(int, header)
        ports = stream.readline().split()
        if len(ports) != m:
            raise ValueError("NAND output width")
        graph = w.Graph(n)
        ids = [0, 1] + [i * 2 for i in range(1, n + 1)]
        for line in stream:
            if not line.strip():
                continue
            a, b = map(int, line.split())
            if min(a, b) < 0 or max(a, b) >= len(ids):
                raise ValueError("non-topological NAND input")
            ids.append(graph.join(ids[a], ids[b]) ^ 1)
        if len(ids) != total or any(not 0 <= int(p) < total for p in ports):
            raise ValueError("NAND dimensions")
    inputs = [f"x{i}" for i in range(n)]
    outs = [(f"y{i}", ids[int(z)]) for i, z in enumerate(ports)]
    head = ["module top(" + ", ".join(inputs + [p for p, _ in outs]) + ");"]
    head += ["  input " + p + ";" for p in inputs] + ["  output " + p + ";" for p, _ in outs]
    return head, inputs, outs, graph


def run(src: Path, d: Path, load: float):
    """Produce native mapped candidates using a bounded cut effort per seed."""
    src, d = Path(src), Path(d)
    if not math.isfinite(load) or load < 0:
        raise ValueError(load)
    if src.stat().st_size > int(os.getenv("LS81_CONE_BYTES", "64000000")):
        raise w.Skip("cone source byte bound")
    head, inputs, outs, graph = parse(src)
    if not inputs or not outs:
        raise w.Skip("empty interface")
    n = len(graph.edges)
    if n > int(os.getenv("LS81_CONE_MAX", "320000")):
        raise w.Skip("cone graph bound")
    budget = int(os.getenv("LS81_CONE_TRIALS", "42000"))
    seconds = float(os.getenv("LS81_CONE_SECONDS", "0"))
    modes = [("ConeCare", 7, 2, 8, False, 147, 18), ("ConeShare", 9, 3, 12, True, 181, 24)]
    if n > 95000:
        modes = modes[1:]
    results = {}
    for name, k, reach, span, sides, relax, fan in modes:
        t = time.monotonic()
        new, values, stats = rewrite(graph, outs, k, reach, span, sides, budget, seconds)
        if stats.get("changed", 0) == 0 or stats["output_ands"] > stats["input_ands"]:
            continue
        dest = d / name
        dest.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest) as tmp:
            scratch = Path(tmp)
            nand = scratch / "reference_nand.v"
            w.write_native(nand, head, inputs, values, new)
            if stats["output_ands"] or any(z > 1 and z & 1 for _, z in values):
                raw = w.remap(nand, scratch / "raw.v", relax, 24, fan, 7, 0)
                packed = w.pack(scratch / "raw.v", scratch / "packed.v", 3)
                sized = w.size(scratch / "packed.v", scratch / "net.v", load)
            else:
                raw, packed, sized = {}, {}, dict(area=0, unresolved=0, replaced=0)
                (scratch / "net.v").write_bytes(nand.read_bytes())
            row = dict(
                source=str(src),
                kind="cone81",
                variant=name,
                style=name,
                load=load,
                support=k,
                reach=reach,
                span=span,
                sides=sides,
                stats=stats,
                raw=raw,
                packed=packed,
                sized=sized,
                seconds=round(time.monotonic() - t, 6),
            )
            (scratch / "done.json").write_text(json.dumps(row, indent=2) + "\n")
            (scratch / "net.v").replace(dest / "net.v")
            (scratch / "done.json").replace(dest / "done.json")
            results[name] = row
    return results
