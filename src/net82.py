"""Multi-output arithmetic region discovery on scalar standard-cell netlists."""

from collections import defaultdict, Counter
from pathlib import Path
import re
from pack75 import cell, pin, prefix, wire, tech
from size75 import load as definitions


class Image:
    """Cell IDs are original line offsets, distinct from wire IDs."""

    def __init__(self, path):
        self.lines = Path(path).read_text().splitlines()
        self.lib = definitions()[0]
        self.ops = {}
        self.fa = set()
        self.inv = {}
        self.users = defaultdict(list)
        self.inputs = {}
        self.outputs = {}
        self.driver = {}
        self.wires = set()
        for i, line in enumerate(self.lines):
            self.wires.update(map(int, re.findall(wire + r"(\d+)", line)))
            s = line.strip()
            if s.startswith("assign "):
                x, y = s[7:-1].split(" = ")
                if x.startswith(wire):
                    self.inputs[int(x[len(wire) :])] = y
                else:
                    u = int(y[len(wire) :])
                    self.outputs[x] = u
                    self.users[u].append(-(i + 1))
                continue
            m = cell.match(line)
            if not m:
                if s.startswith(prefix):
                    raise ValueError("unsupported cell syntax")
                continue
            k = m[1]
            kind = k[len(prefix) :].rsplit("_", 1)[0]
            pins = {p: int(x) for p, x in pin.findall(m[2])}
            _, ip, op = self.lib[k]
            if set(pins) != set(ip) | set(op):
                raise ValueError("unsupported cell pins")
            a = tuple(pins[p] for p in ip)
            b = tuple(pins[p] for p in op)
            if kind in ("fa", "ha"):
                self.fa.add(i)
                b = pins["SUM"], pins["COUT"]
            if kind in ("inv", "buf"):
                self.inv[i] = int(kind == "inv")
            for z in b:
                if z in self.driver:
                    raise ValueError("multiple drivers")
                self.driver[z] = i
            for x in a:
                self.users[x].append(i)
            self.ops[i] = (k, a, b)
        self.order = []
        self.delay = Counter()
        self.level = Counter()
        todo = Counter({i: len(a) for i, (k, a, b) in self.ops.items()})
        ready = list(self.inputs)
        for u in ready:
            for i in self.users[u]:
                if i < 0:
                    continue
                todo[i] -= 1
                if not todo[i]:
                    self.order.append(i)
                    k, a, b = self.ops[i]
                    ready.extend(b)
                    for j, z in enumerate(b):
                        delay = (
                            (12 if j == 0 else 9) if i in self.fa else (2 if i in self.inv else 4)
                        )
                        self.delay[z] = max(self.delay[x] for x in a) + delay
                        self.level[z] = max(self.level[x] for x in a) + 1
        if len(self.order) != len(self.ops) or any(
            x not in self.driver and x not in self.inputs for x in self.outputs.values()
        ):
            raise ValueError("cyclic or floating mapped image")
        self.rank = {i: j for j, i in enumerate(self.order)}
        self.edges = {}
        self.pred = defaultdict(dict)
        for i in self.fa:
            _, a, b = self.ops[i]
            for offset, z in enumerate(b):
                steps = []
                parity = 0
                curr = z
                while len(self.users[curr]) == 1 and len(steps) < 32:
                    nxt = self.users[curr][0]
                    if nxt in self.inv:
                        parity ^= self.inv[nxt]
                        steps.append(nxt)
                        curr = self.ops[nxt][2][0]
                    else:
                        if nxt in self.fa:
                            self.edges[i, offset] = (nxt, parity, tuple(steps), curr)
                            self.pred[nxt][curr] = (i, offset, parity, tuple(steps))
                        break

    def components(self):
        remain = set(self.fa)
        for start in self.order[::-1]:
            if start not in remain:
                continue
            group = {start: (0, 0)}
            remain.remove(start)
            q = [start]
            conflict = 0
            for u in q:
                wt, phase = group[u]
                todo = [(v, wt - p, phase ^ x) for v, p, x, _ in self.pred[u].values()]
                for j in (0, 1):
                    if (u, j) in self.edges:
                        v, x, _, _ = self.edges[u, j]
                        todo.append((v, wt + j, phase ^ x))
                for v, w, p in todo:
                    if v not in group:
                        group[v] = w, p
                        q.append(v)
                        remain.remove(v)
                    elif group[v] != (w, p):
                        conflict += 1
            count = Counter(
                w + j for i, (w, p) in group.items() for j in (0, 1) if (i, j) not in self.edges
            )
            yield group, conflict, count

    def regions(self, minimum=4):
        """Discover complete arithmetic words by reverse closure of carry paths.

        Every region contains exactly one observed output per weight. Extend
        across producer rows only when both outputs are already internal. An
        externally tapped term then remains a genuine word input or output.
        """
        depth = Counter()
        length = {}
        for i in self.order:
            if i not in self.fa:
                continue
            choices = [(depth[t], t, v) for t, j, v, _ in self.pred[i].values() if j == 1]
            best = max(choices, default=(0, None, 0))
            depth[i] = best[0] + 1
            length[i] = best[1:]
        taken = set()
        for tail in sorted(self.fa, key=lambda i: (-depth[i], i)):
            if tail in taken or depth[tail] < minimum:
                continue
            path = []
            i = tail
            while i is not None and i not in taken:
                path.append(i)
                i = length[i][0]
            if len(path) < minimum:
                continue
            chosen = {}
            phase = 0
            for j, x in enumerate(path):
                chosen[x] = (len(path) - j - 1, phase)
                phase ^= length[x][1]
            work = path.copy()
            for i in work:
                for t, _, _, _ in self.pred[i].values():
                    if t in chosen or t in taken:
                        continue
                    link = []
                    for o in (0, 1):
                        edge = self.edges.get((t, o))
                        if not edge or edge[0] not in chosen:
                            break
                        wt, pol = chosen[edge[0]]
                        link.append((wt - o, pol ^ edge[1]))
                    if len(link) == 2 and link[0] == link[1] and link[0][0] >= 0:
                        chosen[t] = link[0]
                        work.append(t)
            boundaries = Counter()
            bad = False
            for x, (w, p) in chosen.items():
                for j, z in enumerate(self.ops[x][2]):
                    edge = self.edges.get((x, j))
                    if edge and edge[0] in chosen:
                        if chosen[edge[0]] != (w + j, p ^ edge[1]):
                            bad = True
                    else:
                        boundaries[w + j] += 1
            if bad or len(boundaries) != len(path) + 1 or max(boundaries.values()) != 1:
                continue
            taken.update(chosen)
            yield chosen


def signal(w, phase=0):
    """Signed literal encoding. The two constant drivers are physical wires 0/1."""
    return (w if w < 2 else 2 * w) ^ phase


def base(x):
    return x if x < 2 else x >> 1


class Region:
    """A complete word is an arithmetic component with one export per weight."""

    def __init__(self, net, weights):
        self.removed = set(weights)
        self.weights = weights
        self.rows = defaultdict(list)
        self.result = {}
        self.inverted_ha = 0
        for i, (w, p) in sorted(weights.items()):
            if i not in net.fa or w < 0 or p not in (0, 1):
                raise ValueError("invalid cell, weight or polarity")
            _, args, outs = net.ops[i]
            for x in args:
                pred = net.pred[i].get(x)
                if pred and pred[0] in weights:
                    continue
                self.rows[w].append(signal(x, p))
            if len(args) == 2 and p:
                # ~s + 2*~c = ~a + ~b + 1 for an inverted half adder.
                self.rows[w].append(1)
                self.inverted_ha += 1
            for offset, z in enumerate(outs):
                link = net.edges.get((i, offset))
                if link and link[0] in weights:
                    target, parity, path, _ = link
                    if weights[target] != (w + offset, p ^ parity):
                        raise ValueError("inconsistent weight or phase")
                    self.removed.update(path)
                else:
                    if w + offset in self.result:
                        raise ValueError("ambiguous word output")
                    self.result[w + offset] = (z, p)
        self.width = len(self.result)
        if not self.width or set(self.result) != set(range(self.width)):
            raise ValueError("incomplete word")
        self.boundary = tuple(self.result[i] for i in range(self.width))
        if not self.removed or self.width > 1024 or len(self.removed) > 24000:
            raise ValueError("invalid region bound")
        self.area = sum(net.lib[net.ops[i][0]][0] for i in self.removed)

    def phase_cost(self):
        return (
            sum(p for x, p in self.boundary)
            + self.inverted_ha * 2
            + sum(x & 1 for row in self.rows.values() for x in row if x >= 2)
        )


def cyclic(net, regions):
    """Prove a sound compositional dependency order at every column.

    The coefficient of any bit of weight 2**k vanishes modulo 2**(j+1)
    for j<k. A return path from a low output to a strictly higher input
    is therefore legal. No scalar input may depend on its own prefix.
    """
    removed = {i for r in regions for i in r.removed}
    if sum(len(r.removed) for r in regions) != len(removed):
        raise ValueError("overlapping regions")
    boundary = {}
    words = {}
    before = {}
    tag = -1
    for j, r in enumerate(regions):
        for w, (z, p) in enumerate(r.boundary):
            boundary[z] = tag
            words[tag] = (j, w)
            if w:
                before[tag] = tag + 1
            tag -= 1
    pending = Counter()
    fan = defaultdict(list)
    ready = []

    def insert(i, args):
        sources = set()
        if i in before:
            sources.add(before[i])
        for x in args:
            if x in boundary:
                sources.add(boundary[x])
            elif x in net.driver:
                if net.driver[x] in removed:
                    raise ValueError("unaccounted internal fanout")
                sources.add(net.driver[x])
        if not sources:
            ready.append(i)
        else:
            pending[i] = len(sources)
            for s in sources:
                fan[s].append(i)

    for i in net.order:
        if i not in removed:
            insert(i, net.ops[i][1])
    for i, (j, w) in words.items():
        insert(i, (base(t) for t in regions[j].rows[w]))
    for i in ready:
        for x in fan[i]:
            pending[x] -= 1
            if not pending[x]:
                ready.append(x)
    return sorted(set(j for i, (j, w) in words.items() if pending[i]))


def plan(net, minimum=6):
    if net.inputs.get(0) != "1'b0" or net.inputs.get(1) != "1'b1":
        raise ValueError("missing native constants")
    regions = []
    for weights in net.regions(minimum):
        if len(weights) > 24000 or max(w for w, p in weights.values()) >= 1023:
            continue
        direct = Region(net, weights)
        opposite = Region(net, {i: (w, p ^ 1) for i, (w, p) in weights.items()})
        regions.append(min([direct, opposite], key=lambda x: x.phase_cost()))
        if len(regions) >= 256:
            break
    dropped = 0
    while regions:
        offenders = cyclic(net, regions)
        if not offenders:
            break
        if dropped >= 4:
            indices = set(offenders)
            regions = [r for j, r in enumerate(regions) if j not in indices]
            dropped += len(indices)
        else:
            victim = min(offenders, key=lambda j: len(regions[j].weights))
            regions.pop(victim)
            dropped += 1
    return regions, dropped
