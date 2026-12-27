"""Native V80 block flow. No external reference measurements enter this module.
Inputs: native reference_nand.v or lossless nand.txt, SDC and target period.
"""

from pathlib import Path as P
import re
import shutil
import json
import time
import hashlib
from structure80 import transform, GRID
from envelope80 import map_one
from sdc77 import compile_sdc
from pareto78 import score, write
from drive79 import holdfix
from size75 import size
import polish80
import partition80
from semantic79 import Skip


def rank(r):
    return (r["drc"], max(0, -r["hold"]), max(0, -r["slack"]), r["area"], r["worst"], r["mode"])


def pareto(rows):
    result = []
    for r in sorted(rows, key=lambda r: (r["area"], r["worst"], r["mode"], r["period"])):
        if r["drc"] or r["hold"] < 0:
            continue
        if not result or r["worst"] < result[-1]["worst"]:
            result.append(r)
    return result


def prepare(root, sdc, p):
    base = root / "timing"
    conf = compile_sdc(sdc, base, str(p), top="block")
    polish80.prepare()
    for c in polish80.CORNERS:
        shutil.copyfile(polish80.CACHE / (c + ".libdata"), base / (c + ".libdata"))
    return conf


def search(root, top, suite, name, grid, conf, nets, previous=()):
    started = time.monotonic()
    cfg = conf["constraints"]
    load = cfg["load"]
    offset = sum(cfg[k] for k in ("in_max", "out_max", "setup"))
    products, cache = [], {}

    def record(tag, net, timed, periods):
        for p in periods:
            products.append(
                dict(
                    suite=suite,
                    name=name,
                    period=p,
                    mode=tag,
                    path=str(net),
                    slack=round(p - offset - timed["worst"], 6),
                    **{
                        k: timed[k]
                        for k in (
                            "sha256",
                            "area",
                            *(key for c in polish80.CORNERS for key in (c, c + "_hold")),
                            "worst",
                            "hold",
                            "drc",
                        )
                    },
                )
            )

    def evaluate(tag, net, periods):
        sha = hashlib.sha256(net.read_bytes()).hexdigest()
        if sha not in cache:
            w = root / "scored" / sha
            w.mkdir(parents=True, exist_ok=True)
            cache[sha] = score(w, top, name, sha, net, root / "timing", conf)
        record(tag, net, cache[sha], periods)

    for x in previous:
        # Only current-run points from the untouched native candidate stage.
        assert hashlib.sha256(P(x["path"]).read_bytes()).hexdigest() == x["sha256"]
        cache[x["sha256"]] = x
        record(x["mode"], x["path"], x, [int(float(x["period"]))])
    for tag, net, periods in nets:
        evaluate(tag, net, periods)
        if products[-1]["hold"] < 0:
            text, npads = holdfix(net.read_text())
            if npads:
                out = root / "padded" / tag / str(periods[0])
                out.mkdir(exist_ok=True, parents=True)
                (out / "raw.v").write_text(text)
                size(out / "raw.v", out / "net.v", load)
                evaluate(tag + "Pad", out / "net.v", periods)
    if not products:
        raise ValueError("empty candidate set")
    # Search the two extrema and the area/timing knees. No function names,
    # comparator targets or external timing values are used to select seeds.
    front = pareto(products)
    seeds = []
    if front:
        seeds = [front[0], front[-1]]
        for p in sorted(grid, reverse=True):
            seeds.append(min((r for r in products if r["period"] == p), key=rank))
        if len(front) > 2:
            seeds.append(front[len(front) // 2])
    else:
        seeds = [min(products, key=rank)]
    seeds = list({s["sha256"]: s for s in seeds}.values())[:5]
    for i, r in enumerate(seeds):
        src = P(r["path"])
        # Changes in period only shift setup slack on the combinational
        # path. The electrical boundary, hold checks and netlist are fixed.
        d = root / ("seed" + str(i))
        d.mkdir(exist_ok=True)
        for meta in ("timing.params", "applied.sdc", "constraints.json", "args77"):
            shutil.copyfile(root / "timing" / meta, d / meta)
        shutil.copyfile(src, d / "input.v")
        (d / "source.json").write_text(json.dumps(r))
        outs = polish80.run(d / "input.v", d, load)
        for new in outs:
            tag = "P" + str(i) + "_" + new.name
            evaluate(tag, new / "net.v", grid)
    picks = []
    for p in grid:
        z = min((x for x in products if x["period"] == p), key=rank)
        d = root if len(grid) == 1 else root / ("p%g" % p)
        d.mkdir(exist_ok=True)
        shutil.copyfile(z["path"], d / "mapped.v")
        (d / "choice.json").write_text(json.dumps(z, indent=2))
        picks.append(z)
    front = pareto(products)
    write(root / "points.csv", products)
    write(root / "choices.csv", picks)
    if front:
        write(root / "front.csv", front)
    print(
        "SEARCH",
        suite,
        name,
        len(products),
        len(cache),
        len(front),
        round(time.monotonic() - started, 2),
        flush=True,
    )
    return products, picks, front


def collect_structures(d, grid):
    for f in sorted(d.glob("*/*/done.json")):
        yield f.parent.name + f.parent.parent.name[-1], f.parent / "net.v", grid


def split_functions(src, d, load, grid):
    try:
        partition80.run(src, d, load)
    except Skip:
        return []
    return [(f.parent.name, f.parent / "net.v", grid) for f in sorted(d.glob("*/done.json"))]


def one(src, out, sdc, period, baseline=None):
    p = float(period)
    conf = prepare(out, sdc, p)
    load = conf["constraints"]["load"]
    top = "top" if src.name == "nand.txt" else re.search(r"\bmodule\s+(\w+)", src.read_text())[1]
    grid = (p,)
    for kind in ("ordered", "window"):
        transform((src, out / "structures" / (kind + "0"), kind, load))
    nets = list(collect_structures(out / "structures", grid))
    nets += split_functions(src, out / "partition", load, grid)
    if src.name != "nand.txt" and p in GRID:
        import semantic79, compact79, prefix79, cubes79, collapse79

        for op in (semantic79, compact79, prefix79, cubes79, collapse79):
            try:
                op.run(src, out / "words", sdc)
            except Skip:
                continue
        nets.extend(
            (f.parents[1].name, f.parent / "net.v", grid)
            for f in sorted((out / "words").glob("*/%g/done.json" % p))
        )
    map_one((src, out / "dual", sdc, p))
    nets.append(("Envelope", out / "dual/net.v", grid))
    from map79 import one as standard

    standard((src, out / "reference", p, 3, 7, 16, 43, 24, 3, sdc))
    nets.append(("LS79", out / "reference/net.v", grid))
    if baseline:
        nets.append(("baseline", baseline, grid))
    search(out, top, "block", top, grid, conf, nets)
