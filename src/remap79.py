"""Dual-phase cover from the independent native reference NAND image.
No external EDA tools. Combinational single-driver scalar wires only."""

import re
import subprocess as sp
import time
from pathlib import Path as P
from functools import lru_cache
from pack75 import tech, prefix, wire, V, MASK, pack

pkg = P(__file__).resolve().parent


@lru_cache(None)
def data():
    area, expr, pins, match, out, table = tech()
    types = [prefix + "inv_1"] + sorted(
        k
        for k in expr
        if 2 <= len(pins[k]) <= 4
        and k.endswith("_1")
        and not any(s in k for s in ("lpflow", "clk", "buf", "dly", "iso"))
    )
    cells = []
    for k in types:
        n = len(pins[k])
        truth = table(expr[k], V[:n]) & MASK[n]
        delay = 10 + 3 * (n - 1)
        if k[len(prefix) :].startswith(("xor", "xnor", "mux", "maj")):
            delay += 8
        cells.append(f"{n} {area[k]//10} {delay} {truth}")
    return types, cells, area, pins, out


def remap(path, dest, relax=130, limit=24, fan=16, mask=7, pre=3):
    start = time.perf_counter()
    types, cells, area, pins, out = data()
    head = []
    pis = []
    outs = []
    edges = [None]
    index = {0: 0, 1: 1}
    unique = {}
    nand = re.compile(r"~\(__leaneda_w(\d+) & __leaneda_w(\d+)\)")
    w = re.compile(r"__leaneda_w(\d+)")

    def add(u, v):
        if u > v:
            u, v = v, u
        if u == 0 or u ^ 1 == v:
            return 0
        if u == 1 or u == v:
            return v
        key = u, v
        if key not in unique:
            unique[key] = 2 * len(edges)
            edges.append(key)
        return unique[key]

    def lookup(x):
        if x in ("1'b0", "1'b1"):
            return int(x[-1])
        return index[int(w.fullmatch(x)[1])]

    if P(path).name == "nand.txt":
        lines = P(path).read_text().splitlines()
        ni, no, nv = map(int, lines[0].split())
        ins = ["x" + str(i) for i in range(ni)]
        ports = ["y" + str(i) for i in range(no)]
        head = (
            ["module top(" + ", ".join(ins + ports) + ");"]
            + ["  input " + i + ";" for i in ins]
            + ["  output " + y + ";" for y in ports]
        )
        for i, a in enumerate(ins):
            r = 2 * len(edges)
            edges.append((0, 0))
            pis.append((r, a))
            index[i + 2] = r
        for i, line in enumerate(lines[2:], ni + 2):
            a, b = map(int, line.split())
            index[i] = add(index[a], index[b]) ^ 1
        assert nv == len(index)
        outs = list(zip(ports, [index[int(y)] for y in lines[1].split()]))
        assert len(outs) == no
    for line in ([] if outs else P(path).read_text().splitlines()):
        s = line.strip()
        if s.startswith(("input ", "output ", "module ")):
            head.append(line)
            continue
        if not s or s.startswith(("wire ", "//", "endmodule")):
            continue
        assert s.startswith("assign ") and s.endswith(";"), s
        lhs, rhs = s[7:-1].split(" = ")
        m = w.fullmatch(lhs)
        if not m:
            outs.append((lhs, lookup(rhs)))
            continue
        z = int(m[1])
        g = nand.fullmatch(rhs)
        if g:
            r = add(index[int(g[1])], index[int(g[2])]) ^ 1
        elif w.fullmatch(rhs) or rhs.startswith("1'b"):
            r = lookup(rhs)
        else:
            assert re.fullmatch(r"[\w$]+(?:\[\d+\])?", rhs), rhs
            r = 2 * len(edges)
            edges.append((0, 0))
            pis.append((r, rhs))
        index[z] = r
    assert outs and pis
    stats = {}
    if pre:
        from factor79 import rewrite

        edges, pis, outs, stats = rewrite(edges, pis, outs, pre)
    stream = [str(len(types)) + " " + str(limit), *cells, str(len(edges))]
    stream.extend(f"{a} {b}" for a, b in edges[1:])
    stream.append(str(len(outs)))
    stream.extend(str(x) for _, x in outs)
    run = sp.run(
        [pkg / "bin/phase79", str(relax), str(mask)],
        input="\n".join(stream) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    graph = []
    users = {}

    def ref(x):
        users[x] = users.get(x, 0) + 1

    for line in run.stdout.splitlines():
        x, k, *a = map(int, line.split())
        graph.append((x, types[k], a))
        for y in a:
            ref(y)
    for _, x in outs:
        ref(x)
    # Bound the fanout of driven nets. Each tree level fans out to at most
    # fan subtrees. Keep output port assignments as loads.
    nxt = 2 * len(edges)
    extra = []
    signals = {}
    for a, c in list(users.items()):
        if c <= fan or a < 2:
            continue

        def distribute(z, count):
            nonlocal nxt
            if count <= fan:
                return [z] * count
            step = max(fan, (count + fan - 1) // fan)
            leaves = []
            for h in range(0, count, step):
                y = nxt
                nxt += 1
                extra.append((y, prefix + "buf_1", [z]))
                leaves.extend(distribute(y, min(count - h, step)))
            return leaves

        signals[a] = distribute(a, c)

    def rd(x):
        return wire + str(signals[x].pop() if x in signals else x)

    driven = [x for x, _ in pis] + [x for x, _, _ in graph + extra]
    lines = head + ["  wire " + wire + str(x) + ";" for x in [0, 1] + driven]
    lines += ["  assign " + wire + str(x) + " = 1'b" + str(x) + ";" for x in range(2)]
    lines += ["  assign " + wire + str(x) + " = " + r + ";" for x, r in pis]
    for x, k, a in graph + extra:
        i = ["." + out[k] + "(" + wire + str(x) + ")"]
        i += [
            "." + p + "(" + (rd(y) if x < 2 * len(edges) else wire + str(y)) + ")"
            for y, p in zip(a, pins[k])
        ]
        lines.append("  " + k + " __leaneda_wcell" + str(x) + " (" + ", ".join(i) + ");")
    for port, x in outs:
        lines.append("  assign " + port + " = " + rd(x) + ";")
    assert not any(signals.values())
    lines.append("endmodule")
    dest = P(dest)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text("\n".join(lines) + "\n")
    return dict(
        aig_nodes=len(unique),
        live=len(edges) - 1 - len(pis),
        stats=stats,
        rounds=run.stderr.strip().splitlines(),
        cells=len(graph) + len(extra),
        area=sum(area[k] for x, k, a in graph + extra) / 10000,
        trees=len(extra),
        wall=round(time.perf_counter() - start, 6),
    )
