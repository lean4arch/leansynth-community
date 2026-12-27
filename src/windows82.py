"""Critical-window tree covers, arbitrary local truth matching and controlled replication."""

from collections import Counter, defaultdict, namedtuple
from functools import lru_cache
from itertools import permutations
from bisect import bisect_right
from heapq import heappop, heappush
from proof82 import (
    CORNERS,
    GATE,
    Gate,
    Logic,
    audit_module,
    check,
    columns,
    digest,
    evaluate,
    io,
    isolated,
    library,
    parse,
    parse_func,
    prove,
    read,
    save,
    scope,
    truth,
)

Sample = namedtuple("Sample", "cell slack fan outside occurrence pins")
Pin = namedtuple("Pin", "late slew cap crossing")
Node = namedtuple("Node", "cell children")
Candidate = namedtuple("Candidate", "kind old trees roots delta slack cross gain")
FEATURES = ("balance", "absorb", "priority", "replicate")


def traces(path):
    data = {}
    mult = {}
    with path.open() as f:
        while True:
            line = f.readline()
            if not line:
                break
            tag, mod, n, k = line.split()
            check(tag == "M" and mod not in data, line)
            mult[mod] = int(n)
            sample = data[mod] = {}
            for _ in range(int(k)):
                t = f.readline().split()
                pins = {
                    t[i]: Pin(float(t[i + 1]), float(t[i + 2]), float(t[i + 3]), int(t[i + 4]))
                    for i in range(6, len(t), 5)
                }
                sample[int(t[0])] = Sample(t[1], float(t[2]), int(t[3]), int(t[4]), int(t[5]), pins)
    return data, mult


def interp(xs, x):
    i = max(0, min(len(xs) - 2, bisect_right(xs, x) - 1))
    return i, (x - xs[i]) / (xs[i + 1] - xs[i])


def lookup(tab, a, b):
    x, y, z = tab
    i, u = interp(x, a)
    j, v = interp(y, b)
    t = i * len(y) + j
    m = t + len(y)
    return (1 - u) * (z[t] + v * (z[t + 1] - z[t])) + u * (z[m] + v * (z[m + 1] - z[m]))


class Model:
    """The score is a proposal filter only. Winners require a complete reload/rebuild."""

    def __init__(self, db, libdata):
        self.db = db
        self.delay = defaultdict(list)
        self.caps = {}
        for line in libdata.read_text().splitlines():
            parts = line.split()
            if parts[0] == "C" and len(parts) == 5:
                cell = parts[1]
            elif cell in db and len(parts) == 7 and parts[1] == "input":
                self.caps[cell, parts[0]] = max(float(parts[3]), float(parts[4]))
            elif cell in db and parts[:2] == ["A", "0"]:
                rem = iter(parts[5:])
                for _ in range(2):
                    n, m = int(next(rem)), int(next(rem))
                    if n and m:
                        vals = [float(next(rem)) for j in range(n + m + n * m)]
                        self.delay[cell, parts[3]].append(
                            (vals[:n], vals[n : n + m], vals[n + m :])
                        )
        self.lut = defaultdict(list)
        self.symmetry = defaultdict(list)
        self.flat = {}
        self.impl = {}
        self.mux = {}
        for key, c in db.items():
            n = len(c.ins)
            if n > 4:
                continue
            mask, cols = columns(n)
            if n >= 2:
                for indices in permutations(range(n)):
                    if indices == tuple(range(n)):
                        continue
                    args = dict(zip(c.ins, (cols[i] for i in indices)))
                    if evaluate(c.expr, args, mask) == c.table:
                        self.symmetry[key].append(indices)
            if n >= 2:
                for op, target in [
                    ("and", 1 << ((1 << n) - 1)),
                    ("or", mask ^ 1),
                    ("xor", 6 if n == 2 else -1),
                ]:
                    if c.table == target:
                        self.flat[key] = op
                        other = self.impl.get((op, n))
                        if not other or (c.area, key) < (db[other].area, other):
                            self.impl[op, n] = key
            if n == 3:
                for i, j, s in permutations(range(3)):
                    if (cols[i] & (mask ^ cols[s])) | (cols[j] & cols[s]) == c.table:
                        self.mux[key] = (i, j, s)
                        break
            # Index each distinct pin permutation, retaining the lightest drive
            # per cell family. Pin-specific NLDM arcs decide tied truth matches.
            if any(
                db[k].ins == c.ins and db[k].table == c.table and (db[k].area, k) < (c.area, key)
                for k in db
            ):
                continue
            for perm in permutations(range(n)):
                pins = dict(zip(c.ins, (cols[i] for i in perm)))
                fn = evaluate(c.expr, pins, mask)
                self.lut[n, fn].append((key, perm))
        check(self.lut and self.delay and self.caps, "empty timing model")

    @lru_cache(None)
    def arc(self, cell, pin, slew_code, load_code):
        return max(lookup(t, slew_code * 0.02, load_code * 0.001) for t in self.delay[cell, pin])

    def lag(self, key, pin, slew, load):
        return self.arc(key, pin, max(1, round(slew / 0.02)), max(1, round(load / 0.001)))

    def estimate(self, tree, times, cap):
        if isinstance(tree, int):
            return times[tree].late
        return max(
            self.estimate(x, times, self.caps[tree.cell, p])
            + self.lag(tree.cell, p, times[x].slew if isinstance(x, int) else 0.08, cap)
            for p, x in zip(self.db[tree.cell].ins, tree.children)
        )

    def balanced(self, leaves, times, op, width, root, load):
        """Generalized Huffman merge with input arrival order and variable fanin."""
        h = []
        for i, v in enumerate(leaves):
            heappush(h, (times[v].late, i, v))
        serial = len(h)
        first = 2 + (len(h) - 2) % (width - 1)
        while len(h) > 1:
            degree = min(first, len(h))
            first = width
            if (op, degree) not in self.impl:
                return
            key = self.impl[op, degree]
            group = [heappop(h) for _ in range(degree)]
            if not h and len(self.db[root].ins) == degree:
                key = root if self.db[root].area > self.db[key].area else key
            q = self.db[key]
            slots = sorted(
                range(degree),
                key=lambda i: self.lag(key, q.ins[i], 0.08, load if not h else 0.003),
                reverse=True,
            )
            children = [0] * degree
            for j, s in enumerate(slots):
                children[s] = group[j][2]
            tree = Node(key, tuple(children))
            heappush(h, (self.estimate(tree, times, load if not h else 0.003), serial, tree))
            serial += 1
        return h[0][2]


def area(tree, db):
    return (
        0 if isinstance(tree, int) else db[tree.cell].area + sum(area(x, db) for x in tree.children)
    )


def depth(tree):
    return 0 if isinstance(tree, int) else 1 + max(map(depth, tree.children))


def materialize(candidate, db, next_id, next_wire):
    old, roots = candidate.old, candidate.roots
    reserved = {g.dest: g for g in old if g.dest in roots}
    pool = [g for g in old if g.dest not in reserved]
    new = []

    def emit(tree, root=None):
        nonlocal next_id, next_wire
        if isinstance(tree, int):
            return tree
        args = tuple(emit(x) for x in tree.children)
        if root is not None:
            which = reserved[root]
            serial, wire = which.serial, which.dest
        elif pool:
            which = pool.pop()
            serial, wire = which.serial, which.dest
        else:
            serial, wire = next_id, next_wire
            next_id += 1
            next_wire += 1
        new.append(Gate(serial, tree.cell, args, wire))
        return wire

    for t, n in zip(candidate.trees, roots):
        emit(t, n)
    support, h = prove(db, old, new, roots)

    def encode(g):
        return [g.serial, g.cell, list(g.args), g.dest]

    return (
        dict(
            kind=candidate.kind,
            roots=list(roots),
            support=support,
            truth_sha256=h,
            old=list(map(encode, old)),
            new=list(map(encode, new)),
            slack=candidate.slack,
            crossing=candidate.cross,
            estimate_ns=round(candidate.gain, 7),
            area_um2=round(candidate.delta, 7),
        ),
        next_id,
        next_wire,
    )


class Windows:
    def __init__(self, model, part, points):
        self.m = model
        self.db = model.db
        self.points = points
        self.high, self.scalar, self.mark = scope(part)
        self.maxid = 0
        self.gates = {}
        for m in GATE.finditer(part):
            i = int(m[2])
            self.maxid = max(self.maxid, i)
            if i in points:
                g = parse(m, self.db)
                if g and points[i].cell == g.cell:
                    self.gates[g.dest] = g

    def info(self, g):
        return self.points[g.serial]

    def out(self, g):
        return self.info(g).pins[self.db[g.cell].out]

    def leaves(self, old):
        out = {}
        for g in old:
            for p, n in zip(self.db[g.cell].ins, g.args):
                out[n] = self.info(g).pins[p]
        return out

    def private(self, n):
        g = self.gates.get(n)
        return (
            g
            and self.scalar[n] == 2
            and not self.mark[n]
            and self.info(g).fan == 1
            and self.info(g).outside == 0
        )

    def proposal(self, kind, old, trees, roots, gain):
        check(isolated(old, roots, self.scalar, self.mark), "nonlocal edit")
        delta = sum(area(t, self.db) for t in trees) - sum(self.db[g.cell].area for g in old)
        ins, _ = io(old)
        crossing = sum(x.crossing for n, x in self.leaves(old).items() if n in ins)
        crossing += sum(self.info(g).outside > 0 for g in old if g.dest in roots)
        return Candidate(kind, old, trees, roots, delta, self.info(old[0]).slack, crossing, gain)

    def balance(self, g):
        m = self.m
        op = m.flat.get(g.cell)
        if not op:
            return
        old = []
        leaves = []

        def grow(a):
            old.append(a)
            args = []
            for x in a.args:
                if len(old) < 12 and self.private(x) and m.flat.get(self.gates[x].cell) == op:
                    args.append(grow(self.gates[x]))
                else:
                    leaves.append(x)
                    args.append(x)
            return Node(a.cell, tuple(args))

        original = grow(g)
        if len(old) < 2 or len(leaves) > 16:
            return
        if len(set(leaves)) != len(leaves):
            return
        times = self.leaves(old)
        if any(times[x].late < 0 for x in leaves):
            return
        load = self.out(g).cap
        before = m.estimate(original, times, load)
        best = None
        for width in range(2, 5):
            tree = m.balanced(leaves, times, op, width, g.cell, load)
            if not tree or depth(tree) > depth(original):
                continue
            gain = before - m.estimate(tree, times, load)
            if gain < 0.015:
                continue
            cand = self.proposal("balance", old, [tree], [g.dest], gain)
            if cand.delta > 1e-5:
                continue
            rank = (gain - 0.002 * cand.delta, -depth(tree))
            if best is None or rank > best[0]:
                best = rank, cand
        return best[1] if best else None

    def absorb(self, g):
        m = self.m
        best = None
        for x in g.args:
            if not self.private(x):
                continue
            h = self.gates[x]
            if len(g.args) + len(h.args) > 5:
                continue
            old = [g, h]
            leaves = sorted(io(old)[0])
            if not 2 <= len(leaves) <= 4:
                continue
            truth_id = truth(self.db, old, leaves, [g.dest])[0]
            options = m.lut.get((len(leaves), truth_id))
            if not options:
                continue
            times = self.leaves(old)
            load = self.out(g).cap
            orig = Node(g.cell, tuple(a if a != x else Node(h.cell, h.args) for a in g.args))
            before = m.estimate(orig, times, load)
            for key, perm in options:
                tree = Node(key, tuple(leaves[i] for i in perm))
                gain = before - m.estimate(tree, times, load)
                delta = self.db[key].area - self.db[g.cell].area - self.db[h.cell].area
                if gain < 0.018 or delta > 0.00001:
                    continue
                rank = (gain - 0.002 * delta, -delta)
                if best is None or rank > best[0]:
                    best = rank, self.proposal("absorb", old, [tree], [g.dest], gain)
        return best[1] if best else None

    def lift(self, g):
        """Cut through a shared child while preserving all of its other sinks."""
        m = self.m
        best = None
        for x in g.args:
            h = self.gates.get(x)
            if not h or not 2 <= self.info(h).fan <= 6 or len(g.args) + len(h.args) > 5:
                continue
            if len(h.args) < 2 or self.out(g).cap > 0.025 or g.args.count(x) != 1:
                continue
            if self.info(g).occurrence != self.info(h).occurrence:
                continue
            old = [g, h]
            leaves = sorted(io(old)[0])
            if not 2 <= len(leaves) <= 4:
                continue
            tt = truth(self.db, old, leaves, [g.dest])[0]
            times = self.leaves(old)
            if any(times[q].cap > 0.045 for q in h.args):
                continue
            load = self.out(g).cap
            orig = Node(g.cell, g.args)
            before = m.estimate(orig, times, load)
            for key, perm in m.lut.get((len(leaves), tt), ()):
                tree = Node(key, tuple(leaves[i] for i in perm))
                gain = before - m.estimate(tree, times, load)
                delta = self.db[key].area - self.db[g.cell].area
                if gain < 0.075 or delta > 5.1:
                    continue
                rank = (gain - 0.002 * delta, -delta)
                if best is None or rank > best[0]:
                    new = [tree, Node(h.cell, h.args)]
                    best = rank, self.proposal("lift", old, new, [g.dest, h.dest], gain)
        return best[1] if best else None

    def skew(self, g):
        """Use only function-preserving pin permutations, ranked by measured arrival."""
        m = self.m
        perms = m.symmetry.get(g.cell)
        if not perms or len(set(g.args)) != len(g.args):
            return
        c = self.db[g.cell]
        times = self.leaves([g])
        if any(t.late < 0 for t in times.values()):
            return
        load = self.out(g).cap
        before = m.estimate(Node(g.cell, g.args), times, load)
        caps = {a: m.caps[g.cell, p] for p, a in zip(c.ins, g.args)}
        best = None
        for perm in perms:
            tree = Node(g.cell, tuple(g.args[i] for i in perm))
            gain = before - m.estimate(tree, times, load)
            if gain < 0.015 or (best and gain <= best.gain):
                continue
            if any(
                times[a].cap > 0.035 and m.caps[g.cell, p] > caps[a] + 1e-6
                for p, a in zip(c.ins, tree.children)
            ):
                continue
            best = self.proposal("skew", [g], [tree], [g.dest], gain)
        return best

    def priority(self, g):
        """Contiguous priority muxes -> balanced data and valid subtrees.
        No mutual exclusion or one-hot assumption on priority conditions.
        """
        m = self.m
        if g.cell not in m.mux:
            return
        chain = []
        orig = g
        while True:
            i, j, s = m.mux[g.cell]
            low, data, sel = g.args[i], g.args[j], g.args[s]
            chain.append((g, data, sel))
            if len(chain) == 8 or not self.private(low) or self.gates[low].cell not in m.mux:
                break
            g = self.gates[low]
        if len(chain) < 4:
            return
        old = [a[0] for a in chain]
        times = self.leaves(old)
        if len(io(old)[0]) > 18 or low < 2 or any(sel < 2 for _, _, sel in chain):
            return

        def mux(key, base, data, sel):
            a, b, s = m.mux[key]
            args = [0] * 3
            args[a], args[b], args[s] = base, data, sel
            return Node(key, tuple(args))

        def split(group, base):
            if len(group) == 1:
                q, d, s = group[0]
                return mux(q.cell, base, d, s) if base is not None else d
            k = len(group) // 2
            left, right = group[:k], group[k:]
            valid = m.balanced(
                [r[2] for r in left], times, "or", min(4, max(2, k)), m.impl["or", 2], 0.004
            )
            return mux(group[0][0].cell, split(right, base), split(left, None), valid)

        if any(("or", i) not in m.impl for i in range(2, 5)):
            return
        tree = split(chain, low)
        baseline = low
        for z, d, s in reversed(chain):
            baseline = mux(z.cell, baseline, d, s)
        gain = m.estimate(baseline, times, self.out(orig).cap) - m.estimate(
            tree, times, self.out(orig).cap
        )
        if gain < 0.10 or depth(tree) >= len(chain):
            return
        return self.proposal("priority", old, [tree], [orig.dest], gain)

    def replicate(self, g):
        """Free a late local receiver from a heavily shared source.
        The original output (including every hierarchical receiver) is retained.
        """
        times = self.leaves([g])
        x = max(g.args, key=lambda n: times[n].late)
        h = self.gates.get(x)
        if not h or g.args.count(x) != 1 or h.dest in h.args or g.dest in h.args:
            return
        z = self.info(h)
        if z.fan < 5 or self.out(h).cap < 0.018 or len(h.args) < 2:
            return
        if z.fan <= z.outside or z.occurrence != self.info(g).occurrence:
            return
        cap = self.out(h).cap
        original = Node(h.cell, h.args)
        sink = Node(g.cell, tuple(original if n == x else n for n in g.args))
        times = self.leaves([g, h])
        if any(times[n].cap > 0.04 for n in h.args):
            return
        key = self.db[g.cell].ins[g.args.index(x)]
        target = self.m.caps[g.cell, key]
        gain = self.m.estimate(original, times, cap) - self.m.estimate(original, times, target)
        if gain < 0.12:
            return
        return self.proposal("replicate", [g, h], [sink, original], [g.dest, h.dest], gain)

    def generate(self):
        order = sorted(
            self.gates.values(), key=lambda g: (self.info(g).slack, -self.out(g).late, g.serial)
        )
        choices = []
        # Extract maximal cones. The lower-cost alternatives are separate trials.
        used = set()
        for g in order:
            if g.serial in used:
                continue
            for fn in (
                self.balance,
                self.absorb,
                self.priority,
                self.replicate,
                self.lift,
                self.skew,
            ):
                cand = fn(g)
                if cand:
                    choices.append(cand)
                    if cand.kind == "balance":
                        used.update(v.serial for v in cand.old)
                        break
        return choices
