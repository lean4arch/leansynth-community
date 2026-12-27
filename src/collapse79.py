"""Collapse small-support Boolean cones by ROBDD elimination and
balanced polarity-aware AND, OR and XOR covers. All cubes are exact."""

from semantic79 import (
    Net,
    Skip,
    build,
    compile_sdc,
    functools,
    json,
    prefix,
    read,
    size,
    tech,
    time,
    wire,
)


def collapse(m, ins, outs, ops, style):
    n = len(ins)
    order = ins if not style % 2 else ins[::-1]
    N = [(n, 0, 0), (n, 1, 1)]
    T = {}

    def node(i, l, h):
        if l == h:
            return l
        if len(N) > 50000:
            raise Skip("budget")
        t = i, l, h
        if t not in T:
            T[t] = len(N)
            N.append(t)
        return T[t]

    @functools.lru_cache(None)
    def inv(x):
        if x < 2:
            return x ^ 1
        i, l, h = N[x]
        return node(i, inv(l), inv(h))

    @functools.lru_cache(None)
    def AND(x, y):
        if not x or not y:
            return 0
        if x == y or y == 1:
            return x
        if x == 1:
            return y
        i, l, h = N[x]
        j, a, b = N[y]
        if i < j:
            a = b = y
        if i > j:
            l = h = x
        return node(min(i, j), AND(l, a), AND(h, b))

    def OR(x, y):
        return inv(AND(inv(x), inv(y)))

    def mux(s, x, y):
        return OR(AND(inv(s), x), AND(s, y))

    v = {0: 0, 1: 1}
    for i, (_, a) in enumerate(order):
        v[a] = node(i, 0, 1)
    for z, x, y in ops:
        v[z] = v[x] if y == None else inv(AND(v[x], v[y]))
    want = [v[x] for _, x in outs]
    a = [v[x] for _, x in ins]
    if len(N) > 35000:
        raise Skip("window")

    def var(i):
        return m.src[order[i][0]]

    def join(L, negative=False):
        if not L:
            return int(not negative)
        if len(L) == 1:
            return m.inv(L[0]) if negative else L[0]
        if len(L) <= 3:
            return m.tree(L, negative)
        block = 3 if style < 2 else 4
        # Each group produces the complemented product. Reduce with NOR.
        work = [m.tree(L[j : j + block], True) for j in range(0, len(L), block)]
        while len(work) > 4:
            work = [
                m.inv(join([m.inv(h) for h in work[j : j + block]]))
                for j in range(0, len(work), block)
            ]
        if len(work) == 1:
            return work[0] if negative else m.inv(work[0])
        q = m.gen("nor" + str(len(work)) + "_1", *sorted(work))
        return m.inv(q) if negative else q

    cache = {0: 0, 1: 1}

    def emit(t):
        if t in cache:
            return cache[t]
        if inv(t) in cache:
            return m.inv(cache[inv(t)])
        a = t
        factors = []
        i, l, h = N[t]
        rev = (l == 1 or h == 1) and (l > 1 or h > 1)
        if rev:
            t = inv(t)
        while t > 1:
            i, l, h = N[t]
            if l == 0:
                factors.append(var(i))
                t = h
            elif h == 0:
                factors.append(m.inv(var(i)))
                t = l
            else:
                break
        if factors:
            if t != 1:
                factors.append(emit(t))
            z = join(factors, rev)
        elif l == inv(h):
            z = m.gen("xor2_1", var(i), emit(l))
        elif style < 4:
            z = m.gen("mux2_1", emit(l), emit(h), var(i))
        else:
            z = m.products([(emit(h), var(i)), (emit(l), m.inv(var(i)))])
        cache[a] = z
        if len(m.g) > 3000:
            raise Skip("size")
        return z

    return [emit(x) for x in want]


def run(src, base, sdc):
    t = time.monotonic()
    head, ins, outs, ops = read(src)
    if len(ins) > 96 or len(ops) > 16000:
        raise Skip("limit")
    for style in range(6):
        m = Net(ins)
        try:
            values = collapse(m, ins, outs, ops, style)
        except Skip:
            continue
        if len(m.g) * 2 > len(ops):
            continue
        kind = "bdd"
        for p in [20, 8, 12, 16, 32, 64]:
            d = base / ("Word" + str(style + 30)) / str(p)
            if (d / "done.json").exists():
                continue
            d.mkdir(parents=True, exist_ok=True)
            conf = compile_sdc(sdc, d, str(p), top="block")
            fan = 8 if p <= 12 or style == 0 else 14 if p <= 20 else 24
            initial = m.n
            m.emit(head, outs, values, d, fan)
            m.n = initial
            a = size(d / "raw.v", d / "net.v", conf["constraints"]["load"])
            (d / "done.tmp").write_text(
                json.dumps(
                    dict(
                        source=str(src),
                        kind=kind,
                        style=style,
                        period=p,
                        fan=fan,
                        sized=a,
                        seconds=time.monotonic() - t,
                    )
                )
            )
            (d / "done.tmp").rename(d / "done.json")
            if p == 20:
                print(base, style, kind, a["area"], flush=True)
