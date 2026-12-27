"""Bounded ROBDD extraction from a Lean reference NAND DAG.
Propose word operators only after exact equality on every output bit.
AIGER and synthesis result files from third-party tools are never read."""

import re
import time
import functools
import json
import collections
from pack75 import tech, prefix, wire
from size75 import size
from sdc77 import compile_sdc


class Skip(Exception):
    pass


def read(src):
    head = []
    ins = []
    outs = []
    ops = []

    def num(x):
        return int(x.split(wire)[1]) if x.startswith(wire) else int(x[-1])

    for l in src.read_text().splitlines():
        s = l.strip()
        if s.startswith(("input ", "output ", "module ")):
            head.append(l)
        if not s.startswith("assign "):
            continue
        a, b = s[7:-1].split(" = ")
        if not a.startswith(wire):
            outs.append((a, num(b)))
            continue
        z = num(a)
        if b.startswith("~("):
            u, v = b[2:-1].split(" & ")
            ops.append((z, num(u), num(v)))
        elif b.startswith((wire, "1'b")):
            ops.append((z, num(b), None))
        else:
            ins.append((b, z))
    return head, ins, outs, ops


def bits(s):
    return int(re.search(r"(\d+)\]$", s)[1])


def build(ins, outs, ops, style):
    # Choose an ordering from the input bus shape, without assuming functions.
    widths = collections.Counter(n.split("[")[0] for n, z in ins)
    byword = sorted(widths, key=lambda x: -widths[x])
    ni = len(ins)
    no = len(outs)
    arithmetic = ni % 2 == 0 and no in (ni // 2, ni // 2 + 1) and ni >= 12
    if arithmetic:
        a, b = ins[: ni // 2], ins[ni // 2 :]
        order = [r for pair in zip(a[::-1], b[::-1]) for r in pair]
        nc = 0
    else:
        if ni <= 11:
            ctrl = ins
        else:
            ctrl = [i for i in ins if 1 < widths[i[0].split("[")[0]] <= 8]
            if len(ctrl) > 8:
                ctrl = []
            if not ctrl and ni <= 1536 and len(ops) <= 50000:
                # Detect support chains by Boolean connectivity, independent of names.
                dep = {0: 0, 1: 0}
                for idx, (_, w) in enumerate(ins):
                    dep[w] = 1 << idx
                for z, x, y in ops:
                    dep[z] = dep[x] | dep.get(y, 0)
                small = {dep[w] for _, w in outs if 0 < dep[w].bit_count() <= 18}
                if len(small) >= 3:
                    key = max(
                        small, key=lambda m: (sum((t & m) == t for t in small), m.bit_count(), m)
                    )
                    if sum((t & key) == t for t in small) >= 3:
                        ctrl = [p for j, p in enumerate(ins) if (key >> j) & 1]
            if not ctrl and ni - no in range(1, 10):
                ctrl = ins[: ni - no]
        if not ctrl or len(ctrl) > 18:
            raise Skip("no short control prefix")
        if style % 2:
            ctrl = ctrl[::-1]
        nc = len(ctrl)
        order = ctrl + [p for p in ins if p not in ctrl]
    nodes = [(ni, 0, 0), (ni, 1, 1)]
    unique = {}

    def node(z, l, h):
        if l == h:
            return l
        key = z, l, h
        if key not in unique:
            if len(nodes) >= (1000000 if arithmetic else 150000):
                raise Skip("BDD budget")
            unique[key] = len(nodes)
            nodes.append(key)
        return unique[key]

    @functools.lru_cache(None)
    def op(x, y):
        if not x or not y:
            return 0
        if x == 1:
            return y
        if x == y or y == 1:
            return x
        i, l, h = nodes[x]
        j, p, q = nodes[y]
        if i < j:
            p = q = y
        elif j < i:
            l = h = x
        return node(min(i, j), op(l, p), op(h, q))

    @functools.lru_cache(None)
    def neg(x):
        if x < 2:
            return 1 - x
        i, l, h = nodes[x]
        return node(i, neg(l), neg(h))

    def oor(x, y):
        return neg(op(neg(x), neg(y)))

    def xx(x, y):
        return oor(op(x, neg(y)), op(y, neg(x)))

    v = {0: 0, 1: 1}
    for j, (p, z) in enumerate(order):
        v[z] = node(j, 0, 1)
    for z, x, y in ops:
        v[z] = v[x] if y is None else neg(op(v[x], v[y]))
    f = [v[y] for p, y in outs]
    if arithmetic:
        for sub in [0, 1]:
            co = sub
            guess = []
            for (_, x), (_, y) in zip(a, b):
                u, w = v[x], neg(v[y]) if sub else v[y]
                p = xx(u, w)
                guess.append(xx(p, co))
                co = oor(op(u, w), op(p, co))
            if len(f) > len(guess):
                guess.append(co)
            if f == guess:
                return ("arith", sub, len(nodes))
        raise Skip("not a word sum")

    # Partition each output into control cubes and data cofactors.
    # Merge cubes that have the same data result, including repeated controls.
    def partition(x):
        if nodes[x][0] >= nc:
            return {x: 1}
        i, l, h = nodes[x]
        a = partition(l)
        b = partition(h)
        return {k: node(i, a.get(k, 0), b.get(k, 0)) for k in a.keys() | b.keys()}

    partition = functools.lru_cache(None)(partition)
    groups = [partition(x) for x in f]
    for row in groups:
        for u in row:
            i, l, h = nodes[u]
            if u > 1 and (l > 1 or h > 1):
                raise Skip("nonliteral datapath")
    # Verify a staged selector permutation, including zero/sign fill.
    width = 1 << nc
    if (
        ni == nc + width
        and no % width == 0
        and no * width <= 524288
        and all(re.search(r"\[(\d+)\]$", p) for p, _ in order[:nc])
        and {bits(p) for p, _ in order[:nc]} == set(range(nc))
    ):
        words = []
        for start in range(0, no, width):
            values = []
            for s in range(width):
                row = []
                for x in f[start : start + width]:
                    while nodes[x][0] < nc:
                        i, l, h = nodes[x]
                        x = h if (s >> bits(order[i][0])) & 1 else l
                    row.append(x)
                values.append(row)
            if len(set(values[0])) != width:
                break
            options = []
            for sign in [1, -1]:
                for fill in ["wrap", "zero", "ext"]:

                    def item(j):
                        if 0 <= j < width or fill == "wrap":
                            return values[0][j % width]
                        return 0 if fill == "zero" else values[0][-1]

                    if all(
                        item(i + sign * s) == x
                        for s, row in enumerate(values)
                        for i, x in enumerate(row)
                    ):
                        options.append((sign, fill, values[0]))
            if not options:
                break
            words.append(options[0])
        if len(words) == no // width:
            return "shift", (words, order, nodes), len(nodes)
    return "select", (groups, order, nodes, nc, neg, op), len(nodes)


class Net:
    def __init__(self, ins):
        self.src = {p: i + 2 for i, (p, z) in enumerate(ins)}
        self.n = len(ins) + 2
        self.g = []
        self.memo = {}
        self.pair = {}

    def gen(self, k, *a):
        # Missing roles are implemented from the same Boolean equation using
        # primitives certified by the catalog, with no physical cell aliases.
        from cellcontext import get
        catalog = get()
        if catalog is not None and not catalog.has(k):
            try:
                k = catalog.resolve(k)
            except KeyError:
                return self.decompose(k, a)
        key = k, a
        if key not in self.memo:
            z = self.n
            self.n += 1
            self.g.append((k, a, (z,)))
            self.memo[key] = z
        return self.memo[key]

    def decompose(self, name, args):
        from cellcontext import _ROLES, get
        import ast
        role = name.rsplit("_", 1)[0]
        if role not in _ROLES:
            raise Skip("no applicable implementation for " + role)
        inputs, outputs = _ROLES[role]
        if len(outputs) != 1 or len(inputs) != len(args):
            raise Skip("unsupported primitive arity")
        env = dict(zip(inputs, args))
        catalog = get()

        def product(x, y):
            if catalog.has("and2_1"):
                return self.gen("and2_1", x, y)
            if catalog.has("nand2_1"):
                return self.inv(self.gen("nand2_1", x, y))
            if catalog.has("nor2_1"):
                return self.gen("nor2_1", self.inv(x), self.inv(y))
            raise Skip("no two-input product basis")

        def expr(node):
            if isinstance(node, ast.Name):
                return env[node.id]
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
                return self.inv(expr(node.operand))
            if not isinstance(node, ast.BinOp):
                raise Skip("invalid cell equation")
            x, y = expr(node.left), expr(node.right)
            if isinstance(node.op, ast.BitAnd):
                return product(x, y)
            if isinstance(node.op, ast.BitOr):
                return self.inv(product(self.inv(x), self.inv(y)))
            if isinstance(node.op, ast.BitXor):
                return product(self.inv(product(x, y)), self.inv(product(self.inv(x), self.inv(y))))
            raise Skip("unsupported cell operator")

        if role == "inv":
            raise Skip("no inverter")
        return expr(ast.parse(next(iter(outputs.values())), mode="eval").body)

    def fa(self, x, y, c):
        from cellcontext import get
        if get() is not None and not get().has("fa_1"):
            propagate = self.gen("xor2_1", x, y)
            return (self.gen("xor2_1", propagate, c),
                    self.gen("a21o_1", propagate, c, self.gen("and2_1", x, y)))
        z = self.n
        self.n += 2
        self.g.append(("fa_1", (x, y, c), (z, z + 1)))
        return z, z + 1

    def inv(self, x):
        if x < 2:
            return x ^ 1
        if x in self.pair:
            return self.pair[x]
        z = self.gen("inv_1", x)
        self.pair[z] = x
        self.pair[x] = z
        return z

    def tree(self, items, invert=False, disj=False):
        if disj:
            return self.tree([self.inv(x) for x in items], not invert)
        a = sorted(set(items) - {1})
        if 0 in a or any(self.pair.get(x) in a for x in a):
            return int(invert)
        if len(a) < 2:
            x = a[0] if a else 1
            return self.inv(x) if invert else x
        if len(a) > 4:
            m = (len(a) + 3) // 4
            sub = [self.tree(a[i : i + m], True) for i in range(0, len(a), m)]
            return self.gen(("or" if invert else "nor") + str(len(sub)) + "_1", *sub)
        return self.gen(("nand" if invert else "and") + str(len(a)) + "_1", *a)

    def products(self, terms):
        pairs = []
        solo = []
        for x, e in terms:
            if x == 0 or e == 0:
                continue
            if x == 1 or e == 1:
                solo.append(max(x, e))
            else:
                pairs.append((x, e))
        layer = []
        for i in range(0, len(pairs) - 1, 2):
            layer.append(self.gen("a22oi_1", *pairs[i], *pairs[i + 1]))
        if len(pairs) & 1:
            if solo:
                layer.append(self.gen("a21oi_1", *pairs[-1], solo.pop()))
            else:
                layer.append(self.tree(pairs[-1], True))
        layer.extend(self.inv(x) for x in solo)
        return self.tree(layer, True)

    def emit(self, head, outs, values, d, fan):
        assert len(outs) == len(values)
        needed = set(values)
        g = []
        for k, a, z in reversed(self.g):
            if needed.intersection(z):
                needed.update(a)
                g.append((k, a, z))
        g.reverse()
        ar, expr, pins, match, out, table = tech()
        use = collections.Counter(values)
        for k, a, z in g:
            use.update(a)
        routed = {}
        extra = []
        for w, c in list(use.items()):
            if w < 2 or c <= fan:
                continue

            def split(x, n):
                if n <= fan:
                    return [x] * n
                step = max(fan, (n + fan - 1) // fan)
                r = []
                for j in range(0, n, step):
                    y = self.n
                    self.n += 1
                    extra.append(("buf_1", (x,), (y,)))
                    r.extend(split(y, min(step, n - j)))
                return r

            routed[w] = split(w, c)

        def rd(x):
            return wire + str(routed[x].pop() if x in routed else x)

        lines = head + ["  wire " + wire + str(j) + ";" for j in range(self.n)]
        lines += ["  assign " + wire + str(j) + " = 1'b" + str(j) + ";" for j in range(2)]
        for p, x in self.src.items():
            lines.append(f"  assign {wire}{x} = {p};")
        for i, (k, a, z) in enumerate(g + extra):
            typ = prefix + k
            ips = pins[typ] if len(z) == 1 else ("A", "B", "CIN")
            ops = [out[typ]] if len(z) == 1 else ["SUM", "COUT"]
            assert len(ips) == len(a) and len(ops) == len(z)
            args = ["." + p + "(" + wire + str(x) + ")" for p, x in zip(ops, z)]
            args += [
                "." + p + "(" + (rd(x) if i < len(g) else wire + str(x)) + ")"
                for p, x in zip(ips, a)
            ]
            lines.append(f"  {typ} __leaneda_wcell{i} (" + ", ".join(args) + ");")
        for (p, _), x in zip(outs, values):
            lines.append("  assign " + p + " = " + rd(x) + ";")
        assert not any(routed.values())
        lines.append("endmodule")
        (d / "raw.v").write_text("\n".join(lines) + "\n")


def mapword(m, ins, outs, desc, style):
    kind, info, count = desc

    def var(i):
        return m.src[order[i][0]]

    def bit(x):
        if x < 2:
            return x
        i, l, h = nodes[x]
        assert l < 2 and h < 2
        return var(i) if h else m.inv(var(i))

    r = []
    if kind == "arith":
        n = len(ins) // 2
        sub = info
        co = sub
        a = [m.src[p] for p, _ in ins[:n]]
        b = [m.src[p] for p, _ in ins[n:]]
        if sub:
            b = [m.inv(x) for x in b]

        # A sparse prefix supplies selected carries. Within each interval the
        # same physical FA produces both the sum and the local carry.
        @functools.lru_cache(None)
        def prefix(lo, hi):
            if lo + 1 == hi:
                return m.gen("and2_1", a[lo], b[lo]), m.gen("or2_1", a[lo], b[lo])
            mid = (lo + hi) // 2
            u, v = prefix(lo, mid)
            x, y = prefix(mid, hi)
            return m.gen("a21o_1", u, y, x), m.gen("and2_1", v, y)

        span = [n, n // 2, n // 4, 8, 4, 16][style % 6] or 1
        for i in range(n):
            if i and i % span == 0:
                lo = max(0, i - span)
                g, p = prefix(lo, i)
                co = m.gen("a21o_1", p, entry, g) if entry else g
            if i % span == 0:
                entry = co
            y, co = m.fa(a[i], b[i], co)
            r.append(y)
        if len(outs) > n:
            r.append(co)
    elif kind == "shift":
        words, order, nodes = info
        width = len(words[0][2])
        nc = width.bit_length() - 1
        controls = {bits(p): m.src[p] for p, x in order[:nc]}
        for sign, fill, src in words:
            a = [bit(x) for x in src]
            steps = list(range(0, nc, 2))
            for lo in (steps if style % 2 == 0 else steps[::-1]):
                x, y = controls[lo], controls.get(lo + 1, 0)
                en = [
                    m.tree([x if j & 1 else m.inv(x), y if j & 2 else m.inv(y)]) for j in range(4)
                ]

                def at(i):
                    if 0 <= i < width or fill == "wrap":
                        return a[i % width]
                    return 0 if fill == "zero" else a[-1]

                def choose(i):
                    t = [at(i + sign * (j << lo)) for j in range(4)]
                    if len(set(t)) == 1:
                        return t[0]
                    if not y:
                        return m.gen("mux2_1", t[0], t[1], x)
                    if style >= 4:
                        return m.gen("mux4_2", *t, x, y)
                    return m.products(zip(t, en))

                a = [choose(i) for i in range(width)]
            r.extend(a)
    else:
        groups, order, nodes, nc, neg, op = info

        @functools.lru_cache(None)
        def logic(x):
            if x < 2:
                return x
            i, l, h = nodes[x]
            if l < 2 and h < 2:
                return bit(x)
            terms = []
            while x > 1:
                i, l, h = nodes[x]
                if l == 0:
                    terms.append(var(i))
                    x = h
                elif h == 0:
                    terms.append(m.inv(var(i)))
                    x = l
                elif l == 1 or h == 1:
                    if not terms:
                        y = logic(h if l == 1 else l)
                        return m.gen("or2_1", m.inv(var(i)) if l == 1 else var(i), y)
                    break
                else:
                    break
            if terms:
                if x != 1:
                    terms.append(logic(x))
                if len(terms) > 4:
                    mid = 3 if style < 2 else 4
                    return m.gen("nor2_1", m.tree(terms[:mid], True), m.tree(terms[mid:], True))
                return m.tree(terms)
            return m.gen("mux2_1", logic(l), logic(h), var(i))

        for group in groups:
            if all(x <= 1 for x in group):
                r.append(logic(group.get(1, 0)))
            else:
                r.append(m.products((bit(x), logic(e)) for x, e in sorted(group.items()) if x))
    return r


def run(src, base, sdc):
    t = time.monotonic()
    head, ins, outs, ops = read(src)
    if len(ins) > 1400:
        raise Skip("pin budget")
    ok = 0
    for pos in [0, 1]:
        try:
            desc = build(ins, outs, ops, pos)
        except Skip:
            continue
        for style in range(pos, 6, 2):
            m = Net(ins)
            values = mapword(m, ins, outs, desc, style)
            for p in [20, 8, 12, 16, 32, 64]:
                d = base / ("Word" + str(style)) / str(p)
                if (d / "done.json").exists():
                    continue
                d.mkdir(parents=True, exist_ok=True)
                conf = compile_sdc(sdc, d, str(p), top="block")
                # Rebuild for each period, choosing between tightly and loosely loaded trees.
                fan = (
                    (10 if p <= 12 else 16 if p <= 20 else 23)
                    if style < 2
                    else (12 if style >= 4 else 28)
                )
                initial = m.n
                m.emit(head, outs, values, d, fan)
                m.n = initial
                a = size(d / "raw.v", d / "net.v", conf["constraints"]["load"])
                (d / "done.tmp").write_text(
                    json.dumps(
                        dict(
                            source=str(src),
                            style=style,
                            period=p,
                            kind=desc[0],
                            nodes=desc[2],
                            fan=fan,
                            sized=a,
                            seconds=time.monotonic() - t,
                        )
                    )
                )
                (d / "done.tmp").rename(d / "done.json")
                if p == 20:
                    print(base, desc[0], style, a["area"], a["unresolved"], flush=True)
                ok += 1
    if not ok:
        raise Skip("no match")
