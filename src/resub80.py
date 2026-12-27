"""Post-map Boolean resubstitution using earlier signals as divisors.
Treat local cut leaves as independent variables. A replacement must agree on
all assignments. Never depend on don't-cares, input order or circuit names.
"""

from collections import Counter, defaultdict
from itertools import combinations
import re
from pack75 import tech, cell, pin, wire, prefix
from size75 import size, load as cell_load
from functools import lru_cache


@lru_cache(None)
def vectors(n):
    return tuple(sum(1 << r for r in range(1 << n) if r >> i & 1) for i in range(n))


def resub(src, d, load):
    areas, expr, pins, match, output, tt = tech()
    # Half/full adders can be resized. Keep all multi-output cells opaque,
    # including drive grades omitted from the single-output matching table.
    library = cell_load()[0]
    raw = src.read_text().splitlines()
    users = Counter()
    driver = {}
    g = {}
    fan = defaultdict(list)
    roots = []

    def wires(l):
        return [int(i) for i in re.findall(wire + r"(\d+)", l)]

    for idx, l in enumerate(raw):
        m = cell.match(l)
        if not m:
            if l.lstrip().startswith("assign ") and not l.lstrip().startswith("assign " + wire):
                roots += wires(l)
            continue
        k = m[1]
        p = {a: int(b) for a, b in pin.findall(m[2])}
        ins = tuple(p[u] for u in library[k][1])
        outs = tuple(v for u, v in p.items() if u not in library[k][1])
        assert outs
        g[idx] = k, ins, outs
        for v in outs:
            assert v not in driver
            driver[v] = idx
        for v in ins:
            fan[v].append(idx)
        users.update(ins)
    users.update(roots)
    # Topological order includes cells placed after their consumers in the text.
    pending = {i: sum(x in driver for x in a) for i, (k, a, z) in g.items()}
    order = [i for i in g if not pending[i]]
    depth = Counter()
    for i in order:
        k, a, z = g[i]
        for v in z:
            depth[v] = 1 + max(depth[x] for x in a)
            for j in fan[v]:
                pending[j] -= 1
                if not pending[j]:
                    order.append(j)
    assert len(order) == len(g)
    rank = {j: i for i, j in enumerate(order)}
    changed = set()

    def one(v):
        idx = driver.get(v)
        if idx is None or idx in changed:
            return None
        k, a, z = g[idx]
        if len(z) > 1 or len(a) > 4 or k not in expr or "__buf_" in k:
            return None
        return idx

    # Exact marginal cost for a one-gate replacement. Reconnected inputs
    # keep their references, including logic shared outside the window.
    def saved(i, args):
        delta = Counter(args)
        gone = {i}
        work = [i]
        cost = 0
        while work:
            cur = work.pop()
            k, a, _ = g[cur]
            cost += areas[k]
            for x in a:
                delta[x] -= 1
                j = driver.get(x)
                if (
                    j is not None
                    and j not in gone
                    and len(g[j][2]) == 1
                    and users[x] + delta[x] == 0
                ):
                    gone.add(j)
                    work.append(j)
            if len(gone) > 30:
                break
        return cost

    visits = 0
    for i in order:
        k, a, z = g[i]
        if len(z) != 1 or not users[z[0]] or len(a) < 2 or one(z[0]) is None:
            continue
        if not any(one(x) is not None and users[x] == 1 for x in a):
            continue
        # An expandable one- or two-level cut and side divisors with no
        # dependencies outside the cut. Earlier rank prevents new cycles.
        leaves = set(a)
        cone = set()
        for x in sorted(a, key=lambda x: (users[x], -depth[x], x)):
            j = one(x)
            if j is None or x not in leaves:
                continue
            extra = (leaves - {x}) | set(g[j][1])
            if len(extra) <= 5:
                leaves = extra
                cone.add(j)
        if not cone or len(leaves) < 2:
            continue
        visits += 1
        if visits > 25000:
            break
        mask = (1 << (1 << len(leaves))) - 1
        values = dict(zip(sorted(leaves), vectors(len(leaves))))
        near = set(cone)
        for x in leaves:
            if len(fan[x]) <= 10:
                near.update(fan[x])
        for j in sorted(near, key=rank.get):
            if rank[j] >= rank[i] or j in changed:
                continue
            typ, b, o = g[j]
            if len(o) == 1 and typ in expr and o[0] not in values and all(x in values for x in b):
                values[o[0]] = tt(expr[typ], [values[x] for x in b]) & mask
        if not all(x in values for x in a):
            continue
        target = tt(expr[k], [values[x] for x in a]) & mask
        # Find a two-input Boolean function by checking consistency of the
        # four joint valuations. Complete unreachable cases in both ways.
        best = (0, 0, "", ())

        def try_cell(typ, args):
            nonlocal best
            level = 1 + max(depth[x] for x in args)
            if level > depth[z[0]] + 1:
                return
            gain = saved(i, args) - areas[typ]
            if gain <= 0:
                return
            assert (tt(expr[typ], [values[x] for x in args]) & mask) == target
            best = max(best, (gain, -level, typ, args))

        available = [v for v in values if users[v] < 9]
        for x in available:
            if values[x] ^ target == mask:
                try_cell(prefix + "inv_1", (x,))
        for x, y in combinations(available[:12], 2):
            u, v = values[x], values[y]
            bits = 0
            care = 0
            for t, m in enumerate((mask & ~(u | v), u & ~v, v & ~u, u & v)):
                if not m:
                    continue
                if m & target and m & ~target:
                    break
                if m & target:
                    bits |= 1 << t
                care |= 1 << t
            else:
                free = 15 ^ care
                bits2 = free
                while True:
                    alt = match.get((2, bits | bits2))
                    if alt:
                        _, typ, perm = alt
                        try_cell(typ, tuple((x, y)[p] for p in perm))
                    if not bits2:
                        break
                    bits2 = (bits2 - 1) & free
        if not best[0]:
            continue
        _, _, typ, args = best
        changed.add(i)
        users.subtract(a)
        users.update(args)
        g[i] = typ, args, z
        connections = [(output[typ], z[0]), *zip(pins[typ], args)]
        raw[i] = (
            "  "
            + typ
            + " "
            + raw[i].split()[1]
            + " ("
            + ", ".join("." + u + "(" + wire + str(v) + ")" for u, v in connections)
            + ");"
        )
    if not changed:
        return dict(changes=0, visited=visits)
    live = set(roots)
    removed = 0
    for i in reversed(order):
        k, a, z = g[i]
        if live.isdisjoint(z):
            raw[i] = None
            removed += 1
        else:
            live.update(a)
    d.mkdir(parents=True, exist_ok=True)
    (d / "raw.v").write_text("\n".join(l for l in raw if l is not None) + "\n")
    return dict(
        changes=len(changed),
        removed=removed,
        visited=visits,
        sized=size(d / "raw.v", d / "net.v", load),
    )
