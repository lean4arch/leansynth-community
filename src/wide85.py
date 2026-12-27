"""V85 load-profile DAG mapping and criticality-ordered, capacitive fanout.
Use only library data and the current combinational design. A single common
speed recipe keeps both leave-one-out runs comparable to the full run.
"""

from polish80 import CORNERS
from pathlib import Path as P
import re
import subprocess as sp
import time
import json
from tempfile import TemporaryDirectory
from pack75 import prefix, wire, pack
from size75 import size, load as sizing_library
from drive79 import holdfix
from semantic80 import Skip
import cone81

pkg = P(__file__).resolve().parent
from timing82 import timed_cells


def balance_tree(graph, pis, outs, nxt, load, slew, fan=7):
    """Joint fanout/drive decisions in reverse order, using actual receiving pins.

    Gate records from phase are topological. Sink tuples are (cell, slot, u-pF,
    remaining ps); a negative cell denotes an external port. At a split, all
    original consumers are reassigned once. A clone drives a subset of them and
    has exactly the original function and physical input order. Its incoming
    loads are charged to the driver's predecessors in this same reverse pass.
    """
    from collections import defaultdict
    from bisect import bisect_right
    from timing82 import db

    lib, caps, limits, equiv = sizing_library()
    _, arcs = db()
    _, _, _, pins, out = timed_cells(slew, load)
    tap = round(load * 1e6)
    source = 6 * bisect_right((65, 170, 445, 1075), round(slew * 1000))

    def cb(c):
        return bisect_right((2800, 7000, 17500, 42500, 105000), c)

    def sb(v):
        return 6 * bisect_right((65, 170, 445, 1075), v)

    def inp(k, j):
        return round(caps[k][pins[k][j]] * 1e6)

    def bound(k):
        return round(limits[k].get(out[k], 1.0) * 1e6)

    def area(k):
        return lib[k][0]

    std = prefix + "buf_1"
    # A characterized non-inverting buffer, never a clock or conditional cell.
    from pack75 import tech

    _, expr, _, _, _, truth = tech()
    assert len(pins[std]) == 1 and (truth(expr[std], (2,)) & 3) == 2
    options = {}

    def candidates(k):
        if k not in options:
            valid = [
                u
                for u in equiv.get(k, [k])
                if u in pins
                and u in out
                and all((c, u, out[u], p) in arcs for c in range(len(CORNERS)) for p in pins[u])
            ]
            assert k in valid, k
            options[k] = tuple(dict.fromkeys([k, *valid[:3], valid[-1]]))
        return options[k]

    # Small per-pin envelopes; these are estimates for choosing routes only.
    # In each bin choose the maximum delay and transition across the three views.
    cache = {}

    def price(k):
        if k not in cache:
            cache[k] = [[max(row) for row in zip(*(arcs[c, k, out[k], p] for c in range(len(CORNERS))))] for p in pins[k]]
        return cache[k]

    cells = {z: [k, list(a)] for z, k, a in graph}
    order = [z for z, _, _ in graph]
    ports = list(outs)
    loads = defaultdict(int)
    for _, v in ports:
        loads[v] += tap
    for z, k, a in graph:
        for j, v in enumerate(a):
            loads[v] += inp(k, j)
    arr = defaultdict(int)
    wave = defaultdict(lambda: source)

    def eval_cell(k, a, c):
        i = cb(c)
        t = s = 0
        for j, r in enumerate(price(k)):
            v = a[j]
            idx = i + wave[v]
            t = max(t, arr[v] + r[idx])
            s = max(s, r[idx + 30])
        return t, s

    for z, k, a in graph:
        t, s = eval_cell(k, a, loads[z])
        arr[z] = t
        wave[z] = sb(s)
    peak = max(arr[v] for _, v in ports)
    sinks = defaultdict(list)
    for i, (_, v) in enumerate(ports):
        sinks[v].append((-1 - i, 0, tap, 0))
    stats = dict(buffers=0, clones=0, drives=0, splits=0, critical=0)
    initial = sum(area(k) for _, k, _ in graph)
    clone_budget = 0.012 * initial
    clone_count = min(256, 1 + len(graph) // 100)

    def connect(rows, v):
        for dest, j, _, _ in rows:
            if dest < 0:
                index = -1 - dest
                ports[index] = (ports[index][0], v)
            else:
                cells[dest][1][j] = v

    def insert(k, a, rows):
        nonlocal nxt
        v = nxt
        nxt += 1
        cells[v] = [k, list(a)]
        connect(rows, v)
        return v

    def buffer_choice(rows, w):
        load_sum = sum(i[2] for i in rows)
        worst = max(i[3] for i in rows)

        def key(k):
            r = price(k)[0]
            i = cb(load_sum) + w
            return (
                max(0, load_sum - int(0.87 * bound(k))),
                r[i] + r[i + 30] // 5 + round(8 * area(k)),
                area(k),
            )

        k = min(candidates(std), key=key)
        return k, inp(k, 0), worst + price(k)[0][cb(load_sum) + w]

    def branch(z, rows):
        k, c, tail = buffer_choice(rows, wave[z])
        v = insert(k, [z], rows)
        stats["buffers"] += 1
        return (v, 0, c, tail)

    def charge(dest, k, a, rows):
        load_sum = sum(i[2] for i in rows)
        worst = max(i[3] for i in rows)
        ix = cb(load_sum)
        for j, r in enumerate(price(k)):
            v = a[j]
            sinks[v].append((dest, j, inp(k, j), worst + r[ix + wave[v]]))

    def rank(rows):
        return sorted(rows, key=lambda r: (-r[3], -r[2], r[0], r[1]))

    # Form bounded, capacitance-limited subtrees behind the hottest receivers.
    # Collapse each level before planning the next. Singleton groups stay direct.
    def reduce(z, rows):
        rows = rank(rows)
        while len(rows) > fan:
            new = rows[:1]
            group = []
            c = 0
            for x in rows[1:]:
                if len(group) >= fan or (len(group) >= 2 and c + x[2] > 57000):
                    new.append(branch(z, group))
                    c = 0
                    group = []
                group.append(x)
                c += x[2]
            if len(group) > 1:
                new.append(branch(z, group))
            else:
                new.extend(group)
            assert len(new) < len(rows)
            rows = rank(new)
        return rows

    for z in reversed(order):
        k, a = cells[z]
        rows = sinks.pop(z)
        assert rows
        rows = reduce(z, rows)
        total = sum(i[2] for i in rows)
        critical = arr[z] + rows[0][3] >= 0.88 * peak
        # Drive changes and clones trade off late arrival against area and the
        # capacitance imposed on predecessors. Isolated changes are evaluated
        # against the direct implementation under the same approximations.
        if total > 0.85 * bound(k) or (critical and (len(rows) >= 3 or total > 15500)):
            stats["critical"] += int(critical)
            weight = 5 if critical else 24

            def drive(u, part):
                c = sum(i[2] for i in part)
                t, s = eval_cell(u, a, c)
                late = t + part[0][3] + s // 6
                excess = max(0, c - int(0.91 * bound(u)))
                penalty = sum(max(0, inp(u, j) - inp(k, j)) for j in range(len(a))) // 110
                return excess, late + penalty + round(area(u) * weight), area(u)

            choices = candidates(k)
            best, now = min((drive(u, rows), u) for u in choices)
            decision = None
            if len(rows) >= 3:
                for m in sorted({1, len(rows) // 2}):
                    hot, side = rows[:m], rows[m:]
                    bk, bcap, btail = buffer_choice(side, wave[z])
                    combined = rank(hot + [(0, 0, bcap, btail)])
                    key, u = min((drive(v, combined), v) for v in choices)
                    value = key[0], key[1] + round(weight * area(bk)), key[2] + area(bk)
                    if value < best:
                        best, now = value, u
                        decision = ("buffer", m, bk, bcap, btail)
                    if critical and stats["clones"] < clone_count and len(a) <= 4:
                        # The driven loads of first-order ancestors bound admissible copying.
                        def safe_copy(u):
                            return area(u) <= clone_budget and all(
                                v not in cells or loads[v] + inp(u, j) <= 0.82 * bound(cells[v][0])
                                for j, v in enumerate(a)
                            )

                        eligible = [v for v in choices if safe_copy(v)]
                        if not eligible:
                            continue
                        left, u = min((drive(v, hot), v) for v in choices)
                        right, v = min((drive(w, side), w) for w in eligible)
                        extra = sum(inp(v, j) for j in range(len(a))) // 140
                        value = (
                            max(left[0], right[0]),
                            max(left[1], right[1]) + round(weight * min(area(u), area(v))) + extra,
                            area(u) + area(v),
                        )
                        if value < best:
                            best, now = value, u
                            decision = ("clone", m, v, 0, 0)
            if now != k:
                cells[z][0] = now
                stats["drives"] += 1
            k = now
            if decision:
                what, m, u, c, t = decision
                hot, side = rows[:m], rows[m:]
                if what == "buffer":
                    v = insert(u, [z], side)
                    rows = hot + [(v, 0, c, t)]
                    stats["buffers"] += 1
                    stats["splits"] += 1
                else:
                    v = insert(u, a, side)
                    rows = hot
                    charge(v, u, a, side)
                    clone_budget -= area(u)
                    for j, w in enumerate(a):
                        loads[w] += inp(u, j)
                    stats["clones"] += 1
        charge(z, k, a, rows)
    for v, _ in pis:
        rows = sinks.pop(v, [])
        if rows:
            reduce(v, rows)
    assert set(sinks) <= {0, 1}
    assert clone_budget >= -1e-6
    # Net declarations precede all cell instances; restore strict topological
    # order for the original writer and for downstream passes that require it.
    result = []
    seen = set()
    for root in cells:
        stack = [root]
        while stack:
            v = stack.pop()
            if v < 0:
                v = -v
                if v not in seen:
                    k, a = cells[v]
                    assert all(w not in cells or w in seen for w in a)
                    result.append((v, k, a))
                    seen.add(v)
            elif v in cells and v not in seen:
                stack.append(-v)
                stack.extend(cells[v][1])
    assert len(result) == len(cells)
    return result, ports, stats


def remap(
    path,
    dest,
    relax=-15800,
    limit=20,
    fan=16,
    mask=7,
    pre=3,
    slew=0.1,
    load=0.02,
    policy=3,
    states=True,
    fanout=True,
):
    start = time.perf_counter()
    types, cells, area, pins, out = timed_cells(slew, load)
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
    # Match the limit of the output pin, never the drive suffix alone.
    limits = sizing_library()[2]
    stream.extend(str(min(2147483647, max(1, round(limits.get(k, {}).get(out[k], 1e3) * 1e6)))) for k in types)
    run = sp.run(
        [
            pkg / ("bin/phase85" if states else "bin/phase84"),
            str(relax),
            str(mask),
            str(policy),
            str(round(slew * 1000)),
            str(round(load * 1e6)),
        ],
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
    metrics = {}
    if fanout:
        graph, outs, metrics = balance_tree(graph, pis, outs, 2 * len(edges), load, slew, fan)
        users.clear()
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
        trees=len(extra) + metrics.get("buffers", 0),
        profile=states,
        fanout85=metrics,
        wall=round(time.perf_counter() - start, 6),
    )


def run(src, root, config, periods, states=True, fanout=True):
    if not (states or fanout):
        return {}
    src, root = P(src), P(root)
    head, ins, outs, g = cone81.parse(src)
    count = len(g.edges)
    if count > 78000:
        raise Skip("wide-cut work limit")
    if not g.live(x for _, x in outs):
        raise Skip("no active AND gates")
    load = config["load"]
    slew = config["input_slew"]
    offset = sum(config[k] for k in ("in_max", "out_max", "setup"))
    ticks = sorted(max(1, round(1000 * (x - offset))) for x in periods)
    # One recipe, using the same optimization target in all three scenarios.
    tag = "Wave85" + ("S" if states else "") + ("F" if fanout else "")
    recipes = [(tag, 0, 3, min(ticks), 7)]
    result = {}
    for key, pre, policy, delay, fan in recipes:
        d = root / key
        d.mkdir(exist_ok=True, parents=True)
        started = time.monotonic()
        with TemporaryDirectory(dir=d) as tmp:
            t = P(tmp)
            raw = remap(
                src,
                t / "raw.v",
                -delay,
                24 if count <= 6000 else 11,
                fan,
                7,
                pre,
                slew,
                load,
                policy,
                states,
                fanout,
            )
            (t / "raw.v").replace(t / "packed.v")
            packed = dict(skipped=True)
            text, pads = holdfix((t / "packed.v").read_text())
            if pads:
                (t / "packed.v").write_text(text)
            sized = size(t / "packed.v", t / "net.v", load)
            row = dict(
                kind="wavefront85",
                states=states,
                fanout=fanout,
                variant=key,
                source=str(src),
                fan=fan,
                pre=pre,
                policy=policy,
                ticks=delay,
                raw=raw,
                packed=packed,
                hold_pads=pads,
                sized=sized,
                seconds=round(time.monotonic() - started, 5),
            )
            (t / "net.v").replace(d / "net.v")
            (d / "done.json").write_text(json.dumps(row))
            result[key] = row
    return result
