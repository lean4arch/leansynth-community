"""Independent V84 waveform-state technology mapping.
The V82 NAND reader and serializer are retained. The mapper consumes an
additional per-cell conservative capacitive limit and emits the original
literal/cell/pin interface. It has no dependency on search or live results.
"""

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


def remap(path, dest, relax=-15800, limit=20, fan=16, mask=7, pre=3, slew=0.1, load=0.02, policy=3):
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
            pkg / "bin/phase84",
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


def run(src, root, config, periods):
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
    recipes = [("LoadArea", 0, 3, max(ticks), 22), ("LoadTime", 0, 3, min(ticks), 7)]
    if count <= 26000:
        recipes.extend(
            [("LoadMid", 3, 3, ticks[len(ticks) // 2], 12), ("LoadFlex", 3, 3, max(ticks), 24)]
        )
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
            )
            # The area branch can recover through dual-output packing. Keep a
            # separate speed endpoint that preserves the mapper's arc choices.
            if key in ("LoadTime", "LoadMid"):
                (t / "raw.v").replace(t / "packed.v")
                packed = dict(skipped=True)
            else:
                packed = pack(t / "raw.v", t / "packed.v", 3)
            text, pads = holdfix((t / "packed.v").read_text())
            if pads:
                (t / "packed.v").write_text(text)
            sized = size(t / "packed.v", t / "net.v", load)
            row = dict(
                kind="wavefront84",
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
