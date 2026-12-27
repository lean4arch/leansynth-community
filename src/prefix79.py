"""Recognize vector recurrences by bounded exact decision diagrams.
No port-name or benchmark-name matches. Cells are emitted only after all
output functions match, including multi-hot and all-zero inputs."""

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


def recognize(ins, outs, ops):
    n = len(ins)
    m = len(outs)
    if m > 2 and n == 2 * (m - 1):
        kind = "scan"
        order = [x for pair in zip(ins[: n // 2][::-1], ins[n // 2 :][::-1]) for x in pair]
    elif m >= 3 and n == 1 << (m - 1):
        kind = "encode"
        order = ins[::-1]
    elif m >= 8 and not m & (m - 1) and n == m + m.bit_length() - 1:
        kind = "rotate"
        order = ins[m:] + ins[:m]
    else:
        raise Skip("shape")
    N = [(n, 0, 0), (n, 1, 1)]
    T = {}

    def node(i, l, h):
        if l == h:
            return l
        if len(N) > 2400000:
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
    if kind == "encode":
        r = [0] * m
        for j, x in enumerate(a):
            for k in range(m - 1):
                r[k] = mux(x, r[k], (j >> k) & 1)
            r[-1] = OR(r[-1], x)
    elif kind == "rotate":
        r = a[:m]
        for j, x in enumerate(a[m:]):
            r = [mux(x, w, r[(k - (1 << j)) % m]) for k, w in enumerate(r)]
    else:
        x, y = a[: n // 2], a[n // 2 :]
        q = 0
        for k in range(2):
            r = []
            for i, t in enumerate(x):
                q = OR(t, AND(inv(y[i - 1]), q))
                r.append(AND(y[i], q))
        r.append(functools.reduce(OR, y, 0))
    if r != want:
        raise Skip((kind, "mismatch", len(N), [i for i, t in enumerate(r) if t != want[i]][:6]))
    return kind, len(N)


def create(m, ins, kind, style):
    a = [m.src[p] for p, _ in ins]
    if kind == "encode":
        row = [(q, []) for q in a]
        while len(row) > 1:
            nxt = []
            for (u, l), (v, h) in zip(row[::2], row[1::2]):
                valid = m.gen("or2_1", u, v)
                bits = [
                    m.gen("mux2_1", x, y, v) if style < 3 else m.products([(x, m.inv(v)), (y, v)])
                    for x, y in zip(l, h)
                ]
                nxt.append((valid, bits + [v]))
            row = nxt
        return row[0][1] + [row[0][0]]
    if kind == "rotate":
        n = next(k for k in range(1, 20) if len(a) == (1 << k) + k)
        w = 1 << n
        r = a[:w]
        control = a[w:]
        ix = list(range(n))
        k = ix.pop(0 if style % 2 else -1)
        groups = [(k,)] + list(zip(ix[::2], ix[1::2]))
        if style in (1, 2, 5):
            groups.reverse()
        for v in groups:
            terms = []
            for j in range(1 << len(v)):
                sel = m.tree(
                    [control[b] if j >> q & 1 else m.inv(control[b]) for q, b in enumerate(v)]
                )
                terms.append((sum(1 << b for q, b in enumerate(v) if j >> q & 1), sel))
            if len(v) == 1 and style >= 4:
                r = [
                    m.gen("mux2_1", u, r[(i - terms[1][0]) % w], terms[1][1])
                    for i, u in enumerate(r)
                ]
            else:
                r = [m.products((r[(i - t) % w], s) for t, s in terms) for i in range(w)]
        return r
    n = len(a) // 2
    x, y = a[:n], a[n:]

    def combine(a, b):
        g, p = a
        h, q = b
        return m.gen("a21o_1", g, q, h), m.gen("and2_1", p, q)

    R = [(x[i], m.inv(y[i - 1])) for i in range(n)]
    if style in (0, 1):
        step = 1
        while step < n:
            R = [combine(R[(i - step) % n], v) for i, v in enumerate(R)]
            step *= 2
        g = [v[0] for v in R]
    else:
        block = [2, 4, 8, 16][style - 2]

        def scan(seq):
            h = 1
            while h < len(seq):
                seq = [v if j < h else combine(seq[j - h], v) for j, v in enumerate(seq)]
                h *= 2
            return seq

        chunks = [scan(R[i : i + block]) for i in range(0, n, block)]
        factors = scan([c[-1] for c in chunks])
        wrap = factors[-1][0]
        g = []
        for i, group in enumerate(chunks):
            seed = wrap if not i else m.gen("a21o_1", wrap, factors[i - 1][1], factors[i - 1][0])
            for h, p in group:
                g.append(m.gen("a21o_1", seed, p, h))
    out = [m.gen("and2_1", u, z) for u, z in zip(g, y)]
    # The last output tests for a nonempty request vector.
    return out + [m.tree(y, False, True)]


def run(src, base, sdc):
    t = time.monotonic()
    head, ins, outs, ops = read(src)
    kind, bdd = recognize(ins, outs, ops)
    for style in range(6):
        m = Net(ins)
        values = create(m, ins, kind, style)
        for p in [20, 8, 12, 16, 32, 64]:
            d = base / ("Word" + str(style + 12)) / str(p)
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
                        nodes=bdd,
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
