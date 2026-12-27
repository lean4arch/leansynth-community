"""Alternating carry phase, sparse full adder coverage, and exact SOP
for low-support multi-output functions. All inputs are from the native frontend."""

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


def carries(m, inputs, outs, sub, tail):
    n = len(inputs) // 2
    a = [m.src[x] for x, _ in inputs[:n]]
    b = [m.src[x] for x, _ in inputs[n:]]
    if sub:
        b = [m.inv(x) for x in b]
    co = sub
    r = []
    for i, (x, y) in enumerate(zip(a, b)):
        if i >= n - tail:
            t, co = m.fa(x, y, co)
        elif i & 1:
            p = m.gen("xnor2_1", x, y)
            t = m.gen("xor2_1", p, co)
            co = m.gen("o21ai_1", p, co, m.gen("nand2_1", x, y))
        else:
            p = m.gen("xor2_1", x, y)
            t = m.gen("xor2_1", p, co)
            co = m.gen("a21oi_1", p, co, m.gen("and2_1", x, y))
        r.append(t)
    if len(outs) > n:
        r.append(co)
    return r


def truth(ins, outs, ops):
    n = len(ins)
    if n > 11:
        raise Skip("input limit")
    allbits = (1 << (1 << n)) - 1
    table = [sum(1 << j for j in range(1 << n) if j >> k & 1) for k in range(n)]
    v = {0: 0, 1: allbits}
    for x, (_, k) in zip(table, ins):
        v[k] = x
    for z, x, y in ops:
        v[z] = v[x] if y is None else allbits ^ (v[x] & v[y])
    f = [v[x] for _, x in outs]
    return table, f, allbits


def minimize(m, ins, tt, style):
    cols, functions, mask = tt
    n = len(cols)

    def cube(x):
        rows = []
        r = mask
        for i, c in enumerate(cols):
            if x & c == x:
                rows.append((i, 1))
                r &= c
            elif not (x & c):
                rows.append((i, 0))
                r &= mask ^ c
        return rows if r == x else None

    def lit(i, b):
        x = m.src[ins[i][0]]
        return x if b else m.inv(x)

    def part(items, inv):
        if not items:
            return int(not inv)
        if len(items) == 1:
            i, b = items[0]
            return lit(i, b ^ inv)
        # Prefer the negative phase (NAND) for a group feeding a NOR.
        if all(not b for _, b in items) and not inv and len(items) <= 4:
            return m.gen("nor" + str(len(items)) + "_1", *sorted(lit(i, 1) for i, b in items))
        return m.tree([lit(i, b) for i, b in items], inv)

    def product(items):
        if len(items) <= 4:
            return part(items, False)
        # Multiple predecoder partitions are explored, with shared literal groups.
        w = 3 + (style % 2)
        h = (style // 2) % n
        l = [x for x in items if (x[0] - h) % n < w]
        r = [x for x in items if x not in l]
        if max(len(l), len(r)) > 4 or not l or not r:
            l, r = items[:4], items[4:]
        return m.gen("nor2_1", part(l, True), part(r, True))

    def cover(x):
        if not x:
            return 0
        u = cube(x)
        if u is not None:
            return product(u)
        # Expand complete minterms, remove redundant product terms, and
        # independently reconstruct the function before mapping.
        terms = []
        rest = x
        while rest:
            j = (rest & -rest).bit_length() - 1
            best = None
            for shift in range(n):
                active = list(range(n))
                for off in range(n):
                    i = (shift + off) % n
                    y = mask
                    for k in active:
                        if i != k:
                            y &= cols[k] if j >> k & 1 else mask ^ cols[k]
                    if not (y & ~x):
                        active.remove(i)
                y = mask
                for k in active:
                    y &= cols[k] if j >> k & 1 else mask ^ cols[k]
                key = ((y & rest).bit_count(), -len(active), y, active)
                if best is None or key > best:
                    best = key
            _, _, y, active = best
            assert y & rest and not (y & ~x)
            terms.append((y, [(k, j >> k & 1) for k in active]))
            rest &= ~y

        def union(t):
            return functools.reduce(int.__or__, [y for y, c in t], 0)

        for k in range(len(terms) - 1, -1, -1):
            left = terms[:k] + terms[k + 1 :]
            if union(left) == x:
                terms = left
        assert union(terms) == x
        return m.tree([product(c) for y, c in terms], False, True)

    union = functools.reduce(int.__or__, functions, 0)
    disjoint = sum(x.bit_count() for x in functions) == union.bit_count()
    i = max(range(len(functions)), key=lambda j: functions[j].bit_count())
    dependent = i if disjoint and cube(union) != None and cube(functions[i]) is None else -1
    r = [cover(f) if j != dependent else 0 for j, f in enumerate(functions)]
    if dependent != -1:
        assert functions[i] == union & ~functools.reduce(
            int.__or__, [x for k, x in enumerate(functions) if i != k], 0
        )
        r[i] = m.tree([cover(union), m.tree(r, True, True)])
    return r


def run(src, base, sdc):
    start = time.monotonic()
    head, ins, outs, ops = read(src)
    arith = len(ins) % 2 == 0 and len(outs) in (len(ins) // 2, len(ins) // 2 + 1) and len(ins) >= 12
    if arith:
        kind, sub, _ = build(ins, outs, ops, 0)
    else:
        tt = truth(ins, outs, ops)
        kind = "cube"
    for style in range(6):
        m = Net(ins)
        if arith:
            n = len(ins) // 2
            if n % 2:
                raise Skip("odd")
            tail = 2 * ((n * style // 6) // 2)
            values = carries(m, ins, outs, sub, tail)
        else:
            values = minimize(m, ins, tt, style)
        for p in [20, 8, 12, 16, 32, 64]:
            d = base / ("Word" + str(6 + style)) / str(p)
            if (d / "done.json").exists():
                continue
            d.mkdir(parents=True, exist_ok=True)
            conf = compile_sdc(sdc, d, str(p), top="block")
            fan = 12 if p <= 12 else 20 if p <= 20 else 25
            initial = m.n
            m.emit(head, outs, values, d, fan)
            m.n = initial
            a = size(d / "raw.v", d / "net.v", conf["constraints"]["load"])
            (d / "done.tmp").write_text(
                json.dumps(
                    dict(
                        source=str(src),
                        style=style,
                        kind=kind,
                        period=p,
                        fan=fan,
                        sized=a,
                        seconds=time.monotonic() - start,
                    )
                )
            )
            (d / "done.tmp").rename(d / "done.json")
            if p == 20:
                print(base, kind, style, a["area"], a["unresolved"], flush=True)
