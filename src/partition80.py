"""Exact two-way functional decomposition for small-support output groups.

Try both polarities and equivalent cofactor classes. Unsupported functions
fall back to ordinary cuts. No input is assumed unreachable.
"""

from compact79 import read, Net, Skip, tech, truth, size, prefix
from pack75 import MASK, V
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
import time
import json


@lru_cache(None)
def matcher():
    area, expr, pins, _, _, table = tech()
    lib = {}
    for k in sorted(expr):
        n = len(pins[k])
        if not (2 <= n <= 4 and k.endswith("_1")):
            continue
        if any(t in k for t in ("lpflow", "clk", "probe", "delay", "buf", "dly", "iso")):
            continue
        for perm in permutations(range(n)):
            for signs in product((0, 1), repeat=n):
                value = table(expr[k], tuple(V[i] ^ (-b) for i, b in zip(perm, signs))) & MASK[n]
                item = (area[k], sum(signs), k[len(prefix) :], perm, signs)
                lib[n, value] = min(lib.get((n, value), item), item)
    return lib


def project(x, bits):
    return sum(((x >> i) & 1) << j for j, i in enumerate(bits))


def lower(ins, funcs, guard, dep, split, rest, mode):
    m = Net(ins)

    def gate(k, *a):
        return m.gen(k + "_1", *a)

    def reduce_gates(op, items):
        items = list(items)
        if not items:
            return int(op == "and")
        while len(items) > 1:
            items = [
                (
                    gate(op + str(len(items[i : i + 4])), *items[i : i + 4])
                    if len(items[i : i + 4]) > 1
                    else items[i]
                )
                for i in range(0, len(items), 4)
            ]
        return items[0]

    @lru_cache(None)
    def negative(bits, values):
        # Negative polarity for each subset, so minterms combine by NOR.
        if not values:
            return 1
        if len(values) == 1 << len(bits):
            return 0
        keep = tuple(
            j for j in range(len(bits)) if any((x ^ (1 << j)) not in values for x in values)
        )
        if len(keep) < len(bits):
            return negative(
                tuple(bits[j] for j in keep), frozenset(project(x, keep) for x in values)
            )
        pins = tuple(m.src[ins[j][0]] for j in bits)
        n = len(pins)
        if n == 1:
            return pins[0] if 0 in values else m.inv(pins[0])
        # A second level of predecoding can amortize inverters and pairs
        # over many users, even when a direct wide gate would fit locally.
        if mode & 4 and n >= 3 and len(values) == 1:
            code = next(iter(values))

            def literal(i):
                return pins[i] if code >> i & 1 else m.inv(pins[i])

            def group(a, b):
                if b - a == 1:
                    return literal(a)
                return gate("nor2", m.inv(literal(a)), m.inv(literal(a + 1)))

            return gate("nand2", group(0, 2), group(2, n))
        mask = MASK[n] ^ sum(1 << x for x in values)
        fit = matcher().get((n, mask))
        if fit:
            _, _, k, perm, signs = fit
            return m.gen(k, *(m.inv(pins[i]) if s else pins[i] for i, s in zip(perm, signs)))
        same = tuple(i for i in range(n) if len({(x >> i) & 1 for x in values}) == 1)
        if same:
            rem = tuple(i for i in range(n) if i not in same)
            part = negative(tuple(bits[i] for i in rem), frozenset(project(x, rem) for x in values))
            fixed = [pins[i] if min(values) >> i & 1 else m.inv(pins[i]) for i in same]
            return gate("nand" + str(len(fixed) + 1), *fixed, m.inv(part))
        return reduce_gates("and", [negative(bits, frozenset([v])) for v in sorted(values)])

    def terms(on):
        rows = {}
        for code in on:
            rows.setdefault(project(code, split), set()).add(project(code, rest))
        classes = {}
        for r, cols in sorted(rows.items()):
            classes.setdefault((frozenset(cols), None if mode & 1 else r), set()).add(r)
        pairs = []
        a = []
        for (cols, _), rs in classes.items():
            x = negative(split, frozenset(rs))
            y = negative(rest, cols)
            if not x or not y:
                a.append(m.inv(x or y))
            else:
                pairs.append((x, y))
        for j in range(0, len(pairs) - 1, 2):
            a.append(gate("o22ai", *pairs[j], *pairs[j + 1]))
        if len(pairs) & 1:
            a.append(gate("nor2", *pairs[-1]))
        return a

    values = [0] * len(funcs)
    others = []
    for i, on in sorted(enumerate(funcs), key=lambda x: len(x[1])):
        if i == dep or not on:
            continue
        a = terms(on)
        values[i] = reduce_gates("or", a)
        others.extend(a if mode & 2 else [values[i]])
    if dep is not None:
        guard_signal = reduce_gates("or", terms(guard))
        neg = []
        if mode & 2 and guard_signal != 1:
            others.insert(0, m.inv(guard_signal))
        for i in range(0, len(others), 4):
            g = others[i : i + 4]
            neg.append(gate("nor" + str(len(g)), *g) if len(g) > 1 else m.inv(g[0]))
        if not mode & 2 and guard_signal != 1:
            neg.insert(0, guard_signal)
        values[dep] = reduce_gates("and", neg)
    return m, values


def enumerate_plans(ins, funcs, cols, mask):
    support = tuple(
        i for i in range(len(ins)) if any(((f ^ (f >> (1 << i))) & (mask ^ cols[i])) for f in funcs)
    )
    if not 3 <= len(support) <= 8 or len(funcs) < 2:
        raise Skip("bounded support")
    codes = tuple(
        sum(((j >> k) & 1) << i for k, i in enumerate(support)) for j in range(1 << len(support))
    )
    sets = [tuple(x for x in codes if (f >> x) & 1) for f in funcs]
    if sum(map(len, sets)) > 1024:
        raise Skip("dense")
    union = tuple(sorted(set().union(*sets)))
    dep = None
    if len(union) == sum(map(len, sets)) and union:
        count = sum(len({(x >> i) & 1 for x in union}) > 1 for i in support)
        if 1 << count == len(union) and max(map(len, sets)) > 1:
            dep = max(range(len(sets)), key=lambda i: len(sets[i]))
    area, expr, pins, _, _, table = tech()
    best = {}
    for split in combinations(support, (len(support) + 1) // 2):
        rest = tuple(i for i in support if i not in split)
        for mode in (range(8) if dep is not None else (0, 1, 4, 5)):
            m, values = lower(ins, sets, union, dep, split, rest, mode)
            tt = [0, mask] + cols[:]
            levels = [0] * len(tt)
            for k, a, (z,) in m.g:
                assert len(tt) == z
                tt.append(table(expr[prefix + k], tuple(tt[j] for j in a)) & mask)
                levels.append(1 + max(levels[j] for j in a))
            assert [tt[j] for j in values] == funcs
            live = set(values)
            cost = 0
            for k, a, (z,) in reversed(m.g):
                if z in live:
                    live.update(a)
                    cost += area[prefix + k]
            depth = max(levels[j] for j in values)
            for key, rank in [
                ("Cost", (cost, depth)),
                ("Depth", (depth, cost)),
                ("Spread" if mode & 2 else "Share", (cost, depth)),
            ]:
                if key not in best or rank < best[key][0]:
                    best[key] = rank, m, values, split, mode
    return best


def run(src, d, load):
    start = time.monotonic()
    if src.name == "nand.txt":
        raise Skip("native representation only")
    if src.stat().st_size > 3000000:
        raise Skip("network size")
    head, ins, outs, ops = read(src)
    cols, funcs, mask = truth(ins, outs, ops)
    best = enumerate_plans(ins, funcs, cols, mask)
    seen = set()
    for k, (_, m, values, split, mode) in best.items():
        if (split, mode) in seen:
            continue
        seen.add((split, mode))
        folder = d / ("Part" + k)
        folder.mkdir(exist_ok=True, parents=True)
        m.emit(head, outs, values, folder, 24)
        if not m.g:
            continue
        z = size(folder / "raw.v", folder / "net.v", load)
        row = dict(
            source=str(src),
            kind="partition",
            split=split,
            mode=mode,
            sized=z,
            seconds=time.monotonic() - start,
        )
        (folder / "done.json").write_text(json.dumps(row))
