"""Multi-output predicate substitution and coordinated DAG extraction.
Every alternate root is equivalent for all primary inputs. An interval
outside the selected branch is unobservable and may be minimized freely.
"""

from collections import Counter, defaultdict
from heapq import heapify, heappop, heappush
from functools import lru_cache
from itertools import combinations
from semantic80 import Skip
import window80 as w
import cover81
import logic81


def intervals(b, limit=768):
    step = [0]

    def AND(a, c):
        return b.conj(a, c)

    def OR(a, c):
        return AND(a ^ 1, c ^ 1) ^ 1

    @lru_cache(None)
    def iso(lo, hi):
        if not lo:
            return (), 0
        if hi == 1:
            return ((),), 1
        if not hi or lo == 1:
            raise ValueError("empty interval")
        i, l, r = b.children(lo)
        j, u, v = b.children(hi)
        if i < j:
            u = v = hi
        if i > j:
            l = r = lo
        k = min(i, j)
        x = 2 * b.order[k]
        neg, a = iso(AND(l, v ^ 1), u)
        pos, c = iso(AND(r, u ^ 1), v)
        free, d = iso(OR(AND(l, a ^ 1), AND(r, c ^ 1)), AND(u, v))
        n = len(neg) + len(pos) + len(free)
        step[0] += n
        if n > limit or step[0] > 120000:
            raise Skip("SOP expansion")
        cubes = tuple((x ^ 1,) + p for p in neg) + tuple((x,) + p for p in pos) + free
        return cubes, OR(b.node(k, a, c), d)

    return iso


def merge(g, items, invert=0):
    q = [(g.depth[t >> 1], t ^ invert) for t in sorted(set(items))]
    if not q:
        return 1 ^ invert
    heapify(q)
    while len(q) > 1:
        u, v = heappop(q)[1], heappop(q)[1]
        x = g.join(u, v)
        heappush(q, (g.depth[x >> 1], x))
    return q[0][1] ^ invert


def flatten(g, live, refs, budget):
    terms = {}
    for v in live:
        a, b = g.edges[v]
        layer = [a, b]
        # Cloning is a candidate: a shared internal product can be absorbed
        # into two different larger products, each with a different late leaf.
        for i in range(budget - 2):
            opts = [
                x for x in layer if not x & 1 and x >> 1 > g.n and (refs[x >> 1] <= 1 or budget > 5)
            ]
            if not opts:
                break
            x = max(opts, key=lambda x: (g.depth[x >> 1], -refs[x >> 1], -x))
            layer.remove(x)
            layer.extend(g.edges[x >> 1])
        terms[v] = sorted(set(layer))
    return terms


def cluster(g, live, refs, target, width):
    terms = flatten(g, live, refs, width)
    pairs = Counter(p for products in terms.values() for p in combinations(products, 2))
    m = [i * 2 for i in range(g.n + 1)] + [0] * (len(g.edges) - g.n - 1)
    uses = 0
    for v in live:
        body = set(terms[v])
        shared = []
        for a, b in sorted(combinations(terms[v], 2), key=lambda p: (-pairs[p], p)):
            if pairs[a, b] < 2:
                break
            if a not in body or b not in body:
                continue
            body.difference_update((a, b))
            shared.append(target.join(m[a >> 1] ^ (a & 1), m[b >> 1] ^ (b & 1)))
            uses += 1
        m[v] = merge(target, shared + [m[x >> 1] ^ (x & 1) for x in body])
    return m, uses


def add_predicates(b, roots, out, old, options):
    iso = intervals(b)

    @lru_cache(None)
    def product(terms):
        return merge(out, [merge(out, ts) for ts in terms], 1)

    def OR(a, c):
        return b.conj(a ^ 1, c ^ 1) ^ 1

    # Rank candidate divisors by the overlap of their exact support.
    @lru_cache(None)
    def sup(x):
        if x < 2:
            return 0
        i, l, r = b.children(x)
        return (1 << i) | sup(l) | sup(r)

    keys = sorted(set((q, z) for q, z in zip(roots, old) if q > 1))
    if len(keys) > 512:
        raise Skip("predicate work")
    count = 0
    for i, f in enumerate(roots):
        if f <= 1:
            continue
        for h in (0, 1):
            options[i].add(product(iso(f ^ h, f ^ h)[0]) ^ h)

        def rank(item):
            a, c = sup(item[0]), sup(f)
            return (-((a & c).bit_count()), (a ^ c).bit_count(), out.depth[item[1] >> 1], item)

        for q, z in sorted(keys, key=rank)[:7]:
            if (q >> 1) == (f >> 1) or not sup(q) & sup(f):
                continue
            # On q, the first interval implements f. Under ~q the second
            # interval implements f. Their union after selection is exactly f.
            pos, h = iso(b.conj(f, q), OR(f, q ^ 1))
            neg, l = iso(b.conj(f, q ^ 1), OR(f, q))
            assert OR(b.conj(q, h), b.conj(q ^ 1, l)) == f
            t = out.mux(z, product(pos), product(neg))
            if t not in options[i]:
                options[i].add(t)
                count += 1
            if len(out.edges) > 100000:
                raise Skip("predicate DAG")
    return count


def solve(g, initial, pool, penalty, rotation):
    refs = [0] * len(g.edges)

    def attach(roots, d):
        work = list(roots)
        cost = 0
        while work:
            i = work.pop() >> 1
            if i <= g.n:
                continue
            refs[i] += d
            assert refs[i] >= 0
            if refs[i] == (d > 0):
                cost += 1
                work.extend(g.edges[i])
        return cost

    selected = initial.copy()
    attach(selected, 1)
    shared = Counter(x >> 1 for row in pool for x in row)
    windows = Counter()
    for i, row in enumerate(pool):
        for z in row:
            if z >> 1 <= g.n:
                continue
            for t in g.edges[z >> 1]:
                windows[t >> 1, i] += 1
    # Pair adjacent roots in an order induced by shared subfunctions.
    # Detach both cones, so a two-output move can profit when neither
    # output by itself can recover the cost of their common MFFC.
    group = defaultdict(list)
    for (node, i), k in windows.items():
        if node > g.n:
            group[node].append(i)
    order = list(range(len(pool)))
    order.sort(key=lambda i: (-g.depth[initial[i] >> 1], i))
    queue = [(i,) for i in order]
    for ids in group.values():
        if 2 <= len(ids) <= 12:
            queue.extend(zip(ids, ids[1:]))
    changes = pairs = 0
    limit = max(1200, len(pool) * 10)
    for k in range(3):
        moved = False
        for ids in (queue if (rotation + k) % 2 == 0 else reversed(queue)):
            if limit <= 0:
                break
            if len(ids) == 2 and len(pool[ids[0]]) * len(pool[ids[1]]) > 80:
                continue
            base = tuple(selected[i] for i in ids)
            area = attach(base, -1)

            def price(roots, c):
                levels = [g.depth[z >> 1] for z in roots]
                return (
                    c + penalty * max(levels),
                    c,
                    sum(levels),
                    -sum(shared[z >> 1] for z in roots),
                    roots,
                )

            best = price(base, area)
            import itertools

            for vals in itertools.product(*(sorted(pool[i]) for i in ids)):
                if vals == base:
                    continue
                cost = attach(vals, 1)
                rollback = attach(vals, -1)
                assert rollback == cost
                best = min(best, price(vals, cost))
                limit -= 1
            roots = best[-1]
            if roots != base:
                moved = True
                changes += 1
                pairs += len(ids) > 1
                for j, z in zip(ids, roots):
                    selected[j] = z
            attach(roots, 1)
        if not moved:
            break
    assert sum(r > 0 for r in refs) == len(g.live(selected))
    return selected, changes, pairs


def candidates(g, outs):
    initial = [x for _, x in outs]
    live = g.live(initial)
    if not live or len(live) > 30000 or len(outs) > 1800:
        raise Skip("DAG budget")
    refs = Counter(z >> 1 for v in live for z in g.edges[v])
    refs.update(z >> 1 for z in initial)
    t = w.Graph(g.n)
    t.edges = g.edges.copy()
    t.depth = g.depth.copy()
    t.unique = g.unique.copy()
    pool = [{x} for x in initial]
    sharing = 0
    for width in (5, 9):
        m, count = cluster(g, live, refs, t, width)
        sharing += count
        for row, x in zip(pool, initial):
            row.add(m[x >> 1] ^ (x & 1))
    proven = 0
    bdd = None
    if g.n <= 260 and len(live) <= 8000 and len(outs) <= 512:
        for order in logic81.orderings(g, outs):
            mark = len(t.edges)
            try:
                b = logic81.BDD(order, 180000)
                _, roots = b.transfer(g, outs)
                tmp = [set(row) for row in pool]
                proved = add_predicates(b, roots, t, initial, tmp)
                # Verify every implemented function, including both branches
                # of each observability-based proposal, before extraction.
                vals, _ = b.transfer(t, outs)
                assert all(
                    all((vals[z >> 1] ^ (z & 1)) == f for z in row) for row, f in zip(tmp, roots)
                )
                pool = tmp
                proven = proved
                bdd = b
                break
            except (Skip, RecursionError):
                t.undo(mark)
    seen = {tuple(initial)}
    for i, weight in enumerate((0, 1, 4, 0)):
        seed = initial if i < 3 else [min(row, key=lambda x: (t.depth[x >> 1], x)) for row in pool]
        sol, n, p = solve(t, seed, pool, weight, i % 2)
        if tuple(sol) in seen:
            continue
        seen.add(tuple(sol))
        nodes = len(t.live(sol))
        if not nodes or nodes > 1.25 * len(live):
            continue
        ports = [(port, z) for (port, _), z in zip(outs, sol)]
        if bdd:
            assert bdd.transfer(t, ports)[1] == roots
        yield t, ports, dict(
            nodes=nodes,
            depth=max(t.depth[x >> 1] for x in sol),
            before=len(live),
            shared_pairs=sharing,
            observability=proven,
            changed=n,
            joint=p,
            weight=weight,
            canonical=bool(bdd),
            alternatives=sum(map(len, pool)),
        )


def run(src, d, cfg, grid):
    return cover81.run(src, d, cfg, grid, candidates, "Joint")
