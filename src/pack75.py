"""Local multi-root standard-cell cover of LeanSynth native-asic images.
Reads the native netlist and selected Liberty library. No external solver.
Each proposal must cover the entire truth table, reduce the actual live area
and respect its estimated required level. Electrical loads are bounded locally;
OpenSTA is an independent check, never a feedback source.
"""

from cells75 import library
from pathlib import Path as P
from collections import Counter, defaultdict
from itertools import permutations
import ast
import re
import time
import os
from functools import lru_cache
import cellcontext

_catalog = cellcontext.get()
prefix = (_catalog.prefix if _catalog is not None else
          next((P(__file__).resolve().parent / "nldm").glob("*tt*.lib")).stem.rsplit("__", 1)[0] + "__")


@lru_cache(None)
def tech():
    db = library(P(__file__).resolve().parent)

    def code(node, ins):
        if isinstance(node, ast.Name):
            return [ins.index(node.id)]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
            return code(node.operand, ins) + [-1]
        assert isinstance(node, ast.BinOp)
        return (
            code(node.left, ins)
            + code(node.right, ins)
            + [{ast.BitAnd: -2, ast.BitOr: -3, ast.BitXor: -4}[type(node.op)]]
        )

    def table(code, t):
        q = []
        for u in code:
            if u >= 0:
                q.append(t[u])
                continue
            if u == -1:
                q[-1] = ~q[-1]
                continue
            v = q.pop()
            if u == -2:
                q[-1] &= v
            elif u == -3:
                q[-1] |= v
            else:
                q[-1] ^= v
        return q[0]

    area = {}
    expr = {}
    pins = {}
    matches = {}
    out = {}
    for k, (a, i, o) in sorted(db.items()):
        if len(o) != 1 and k[len(prefix) :] not in ["ha_1", "fa_1"]:
            continue
        area[k] = round(a * 10000)
        pins[k] = i
        out[k] = next(iter(o))
        codes = {p: code(ast.parse(f, mode="eval").body, i) for p, f in o.items()}
        n = len(i)
        if len(o) == 2:
            order = ["A", "B"] + (["CIN"] if n == 3 else [])
            verify = lambda p: table(codes[p], tuple(V[order.index(x)] for x in i)) & MASK[n]
            assert (verify("SUM"), verify("COUT")) == ((6, 8) if n == 2 else (150, 232))
            continue
        expr[k] = next(iter(codes.values()))
        if (
            n > 4
            or not k.endswith("_1")
            or any(x in k for x in ["lpflow", "clk", "probe", "delay", "buf", "dly", "iso"])
        ):
            continue
        for p in permutations(range(n)):
            f = table(expr[k], tuple(V[j] for j in p)) & MASK[n]
            best = (area[k], k, p)
            if (n, f) not in matches or best < matches[n, f]:
                matches[n, f] = best
    return area, expr, pins, matches, out, table


V = (0xAAAA, 0xCCCC, 0xF0F0, 0xFF00)
MASK = [(1 << (1 << n)) - 1 for n in range(5)]
wire = "__leaneda_w"
cell = re.compile(r"^\s*(" + re.escape(prefix) + r"\w+)\s+\S+\s*\((.*)\);\s*$")
pin = re.compile(r"\.(\w+)\(__leaneda_w(\d+)\)")


def pack(src, dst, mask=3):
    t0 = time.perf_counter()
    area, expr, pins, match, out, table = tech()
    head = []
    end = []
    g = {}
    users = Counter()
    seq = []
    lv = Counter()

    def cost(k):
        return 2 if k[len(prefix) :].startswith(("xor", "xnor", "mux", "maj")) else 1

    for l in P(src).read_text().splitlines():
        m = cell.match(l)
        if not m:
            assert not l.strip().startswith(prefix), l
            if (
                l.lstrip().startswith("assign ")
                and not l.lstrip().startswith("assign " + wire)
                or l.startswith("endmodule")
            ):
                end.append(l)
                users.update(int(x) for x in re.findall(wire + r"(\d+)", l))
            else:
                head.append(l)
            continue
        k = m[1]
        p = {a: int(b) for a, b in pin.findall(m[2])}
        z = p.pop(out[k])
        assert set(p) == set(pins[k]) and z not in g
        args = tuple(p[u] for u in pins[k])
        g[z] = (k, args)
        users.update(args)
        seq.append(z)
    # Native node IDs can skip values. Topologically sort from actual connections.
    order = []
    seen = set()
    active = set()
    for z in seq:
        stack = [z]
        while stack:
            x = stack.pop()
            if x < 0:
                x = -x
                seen.add(x)
                active.remove(x)
                order.append(x)
                k, a = g[x]
                lv[x] = max(lv[y] for y in a) + cost(k)
            elif x in g and x not in seen:
                assert x not in active
                active.add(x)
                stack.append(-x)
                stack.extend(g[x][1])
    peak = max(lv.values())
    req = defaultdict(lambda: peak)
    for z in reversed(order):
        k, a = g[z]
        for y in a:
            req[y] = min(req[y], req[z] - cost(k))
    multi = defaultdict(dict)
    singles = {}
    changed = set()
    dead = set()
    new = {}
    wins = Counter()
    original = sum(area[k] for k, _ in g.values())

    def cuts(z):
        first = tuple(sorted(set(g[z][1])))
        if len(first) > 4:
            return
        queue = [first]
        known = {first}
        for idx, L in enumerate(queue):
            if idx >= 20:
                break
            if idx or len(L) <= 3:
                memo = dict(zip(L, V))
                cone = set()

                def evaluate(x):
                    if x in memo:
                        return memo[x]
                    if x not in g or len(cone) > 11:
                        raise KeyError
                    k, a = g[x]
                    cone.add(x)
                    memo[x] = table(expr[k], [evaluate(j) for j in a])
                    return memo[x]

                try:
                    f = evaluate(z) & MASK[len(L)]
                except KeyError:
                    continue
                yield L, f, cone
            if len(first) == 1 and idx > 4:
                continue
            for x in L:
                if x not in g:
                    continue
                b = tuple(sorted(set(L).difference((x,)).union(g[x][1])))
                if len(b) <= 4 and b not in known:
                    queue.append(b)
                    known.add(b)

    for z in order:
        if users[z] > 7:
            continue
        for L, f, C in cuts(z):
            n = len(L)
            if mask & 1 and ((n == 3 and f in (150, 232)) or (n == 2 and f in (6, 8))):
                multi[L][int(f in (232, 8))] = (z, C)
            if mask & 2 and (n, f) in match:
                a, k, p = match[n, f]
                if len(C) == 1 or max(lv[y] for y in L) + cost(k) > min(lv[z] + 1, req[z]):
                    continue
                if sum(area[g[y][0]] for y in C) > a:
                    singles.setdefault(z, []).append((k, tuple(L[i] for i in p), C))
    # Search the opposite phase of any already available divisor. Only
    # existing earlier nodes may feed a replacement. Match pin permutations
    # against Liberty functions by exhaustive truth-table comparison.
    if not os.environ.get("LS76_NO_PHASE"):
        ranks = {w: i for i, w in enumerate(order)}
        inv = {}
        for w in order:
            k, a = g[w]
            if len(a) == 1 and table(expr[k], V) & 3 == 1:
                inv.setdefault(a[0], w)
                inv[w] = a[0]
        for w in order:
            k, a = g[w]
            if len(a) > 4 or users[w] > 8 or len(set(a)) != len(a):
                continue
            n = len(a)
            orig = table(expr[k], V) & MASK[n]
            for j, x in enumerate(a):
                if x not in inv:
                    continue
                nx = inv[x]
                if ranks.get(nx, -1) >= ranks[w] or nx in a:
                    continue
                flip = [(~v if r == j else v) for r, v in enumerate(V)]
                f = table(expr[k], flip) & MASK[n]
                if (n, f) in match:
                    _, cell2, perm = match[n, f]
                    phase_inputs = list(a)
                    phase_inputs[j] = nx
                    if max(lv[l] for l in phase_inputs) + cost(cell2) <= min(req[w], lv[w] + 1):
                        singles.setdefault(w, []).append(
                            (cell2, tuple(phase_inputs[m] for m in perm), {w})
                        )
                if n == 3 and pins[k][j] == "S" and len(set(pins[k]) & {"A0", "A1", "S"}) == 3:
                    signals = dict(zip(pins[k], a))
                    v = {"A1": signals["A0"], "A2": nx, "B1": signals["A1"], "B2": x}
                    mapp = {q: V[i] for i, q in enumerate(a)}
                    mapp[nx] = ~mapp[x]
                    for alt in ("a22o_1", "a22oi_1"):
                        cell2 = prefix + alt
                        if cell2 not in expr:
                            continue
                        phase_inputs = tuple(v[u] for u in pins[cell2])
                        if (
                            table(expr[cell2], tuple(mapp[u] for u in phase_inputs)) & MASK[n]
                            != orig
                        ):
                            continue
                        if max(lv[l] for l in phase_inputs) + 1 <= min(req[w], lv[w]):
                            singles.setdefault(w, []).append((cell2, phase_inputs, {w}))

    def price(roots, args, k, cone):
        if (
            dead.intersection(roots)
            or dead.intersection(args)
            or not cone.isdisjoint(changed)
            or not cone.isdisjoint(dead)
        ):
            return -1, None
        if any(users[x] > 12 for x in args):
            return -1, None
        # Charge the shared inputs once and count gates only after their final user disappears.
        delta = Counter(args)
        todo = list(roots)
        save = -area[k]
        gone = []
        while todo:
            x = todo.pop()
            if x in changed:
                return -1, None
            save += area[g[x][0]]
            if x not in roots:
                gone.append(x)
            for y in g[x][1]:
                delta[y] -= 1
                if y in g and users[y] + delta[y] == 0 and y not in roots:
                    todo.append(y)
        return save, (delta, gone)

    def commit(roots, k, a, action):
        delta, gone = action
        users.update(delta)
        changed.update(roots)
        dead.update(gone)
        new[roots[0]] = (k, a, roots)
        if len(roots) == 1 and any(x not in g[roots[0]][1] for x in a) and not gone:
            wins["reuse"] += 1
        wins["ha" if len(roots) > 1 and len(a) == 2 else "fa" if len(roots) > 1 else "single"] += 1

    for L, p in sorted(multi.items(), key=lambda q: -len(q[0])):
        if len(p) < 2:
            continue
        (s, C), (c, D) = p[0], p[1]
        k = prefix + ("fa_1" if len(L) == 3 else "ha_1")
        if k not in area:
            continue
        if s == c or max(lv[y] for y in L) + 3 > min(req[s], req[c]):
            continue
        if any(users[x] > 4 or users[x] == 0 for x in (s, c)):
            continue
        gain, act = price((s, c), L, k, C | D)
        if gain > 0:
            commit((s, c), k, L, act)
    for z in reversed(order):
        if z in changed or z in dead:
            continue
        best = 0
        for k, a, C in singles.get(z, ()):
            gain, act = price((z,), a, k, C)
            if gain > best:
                best = gain
                choice = (k, a, act)
        if best:
            commit((z,), *choice)
    lines = []
    total = 0
    for z in order:
        if z in dead or (z in changed and z not in new):
            continue
        k, a, r = new[z] if z in new else (*g[z], (z,))
        assert not dead.intersection(a)
        total += area[k]
        io = list(zip(("SUM", "COUT") if len(r) == 2 else (out[k],), r))
        io += list(zip((("A", "B", "CIN")[: len(a)] if len(r) == 2 else pins[k]), a))
        lines.append(
            "  "
            + k
            + " __leaneda_wcell"
            + str(z)
            + " ("
            + ", ".join("." + p + "(" + wire + str(i) + ")" for p, i in io)
            + ");"
        )
    assert total <= original
    dst = P(dst)
    dst.parent.mkdir(parents=True, exist_ok=True)
    if total == original:
        dst.write_bytes(P(src).read_bytes())
    else:
        dst.write_text("\n".join(head + lines + end) + "\n")
    return dict(
        mask=mask,
        before=original / 10000,
        after=total / 10000,
        cells=len(lines),
        before_cells=len(order),
        fa=wins["fa"],
        ha=wins["ha"],
        single=wins["single"],
        reuse=wins["reuse"],
        seconds=round(time.perf_counter() - t0, 6),
    )
