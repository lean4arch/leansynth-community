"""Share partial cubes and phase-balanced multi-output decode logic."""

from compact79 import (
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
    truth,
    wire,
)


def plan(m, ins, tt, style):
    cols, funcs, univ = tt
    n = len(ins)

    def cubes(x):
        on = x
        acc = []
        while on:
            j = (on & -on).bit_length() - 1
            options = []
            for off in range(n):
                active = list(range(n))
                for k in range(n):
                    i = (k + off) % n
                    z = univ
                    for p in active:
                        if p != i:
                            z &= cols[p] if j >> p & 1 else univ ^ cols[p]
                    if not z & ~x:
                        active.remove(i)
                z = univ
                for p in active:
                    z &= cols[p] if j >> p & 1 else univ ^ cols[p]
                options.append(((on & z).bit_count(), -len(active), z, active))
            span, _, z, active = max(options)
            assert span and not z & ~x
            acc.append(tuple((i, j >> i & 1) for i in active))
            on &= ~z
        return acc

    sets = [cubes(x) for x in funcs]
    union = functools.reduce(int.__or__, funcs, 0)
    guards = cubes(union)
    largest = max(range(len(funcs)), key=lambda i: funcs[i].bit_count())
    dep = (
        largest
        if len(guards) == 1
        and sum(x.bit_count() for x in funcs) == union.bit_count()
        and len(sets[largest]) > 1
        else -1
    )

    def inv(x):
        return m.inv(x)

    def gate(t, *args):
        return m.gen(
            t + ("_2" if style >= 4 and t in ["nand2", "nand3", "nor2", "nor3", "nand4"] else "_1"),
            *args,
        )

    def half(v):
        if len(v) == 0:
            return 0
        if len(v) > 4:
            return m.tree(v, True)
        if len(v) == 1:
            return inv(v[0])
        return gate("nand" + str(len(v)), *sorted(v))

    def term(a):
        if not a:
            return 1
        split = 4 if style % 2 == 0 else 3
        l = [m.src[ins[i][0]] if b else inv(m.src[ins[i][0]]) for i, b in a]
        if len(l) == 1:
            return l[0]
        if len(l) <= 4:
            return m.tree(l)
        if style in (1, 3, 5, 7):
            l = l[::-1]
        if len(l) - split > 4:
            split = 4
        return gate("nor2", half(l[:split]), half(l[split:]))

    def disj(xs, neg=False):
        a = sorted(set(xs) - {0})
        if 1 in a:
            return int(not neg)
        if len(a) < 2:
            return inv(a[0]) if a and neg else a[0] if a else int(neg)
        if len(a) == 2:
            v = gate("nor2", *a)
            return v if neg else inv(v)
        if len(a) > 12:
            k = (len(a) + 2) // 3
            return disj([disj(a[i : i + k]) for i in range(0, len(a), k)], neg)
        msize = max(2, (len(a) + 3) // 4)
        groups = [a[i : i + msize] for i in range(0, len(a), msize)]
        r = [gate("nor" + str(len(g)), *g) if len(g) > 1 else inv(g[0]) for g in groups]
        return m.tree(r) if neg else half(r)

    z = [list(map(term, c)) if i != dep else [] for i, c in enumerate(sets)]
    out = [disj(a) for a in z]
    if dep != -1:
        guard = term(guards[0])
        # Select a multi-fanout group or reuse existing one-hot output pins.
        a = [q for sub in z for q in sub] if style % 4 < 2 else out
        out[dep] = disj(a + [inv(guard)], True)
    return out


def run(src, base, sdc):
    t = time.monotonic()
    head, ins, outs, ops = read(src)
    if len(ins) > 10:
        raise Skip("support")
    tt = truth(ins, outs, ops)
    for style in range(8):
        m = Net(ins)
        values = plan(m, ins, tt, style)
        for p in [20, 8, 12, 16, 32, 64]:
            d = base / ("Word" + str(18 + style)) / str(p)
            if (d / "done.json").exists():
                continue
            d.mkdir(parents=True, exist_ok=True)
            conf = compile_sdc(sdc, d, str(p), top="block")
            fan = 12 if p <= 12 else 18 if p <= 20 else 28
            initial = m.n
            m.emit(head, outs, values, d, fan)
            m.n = initial
            a = size(d / "raw.v", d / "net.v", conf["constraints"]["load"])
            (d / "done.tmp").write_text(
                json.dumps(
                    dict(
                        source=str(src),
                        kind="decode",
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
                print(base, style, a["area"], flush=True)
