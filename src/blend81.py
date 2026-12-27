"""Compose Boolean decomposition, window resynthesis and ordered prefix balancing."""

import hashlib
import json
import time
from pathlib import Path as P
from tempfile import TemporaryDirectory
import cone81
import ordered80
import window80
import remap81
import remap79
from drive79 import holdfix
from size75 import size
from pack75 import pack


def run(folder, dest, cfg, grid):
    offset = sum(cfg[k] for k in ("in_max", "out_max", "setup"))
    slow = max(1, round(1000 * (max(grid) - offset)))
    fast = max(1, round(1000 * (min(grid) - offset)))
    seen = set()
    ret = {}

    def submit(src, tag, stats, speed):
        h = (hashlib.sha256(src.read_bytes()).digest(), speed)
        if h in seen:
            return
        seen.add(h)
        out = dest / tag
        out.mkdir(parents=True, exist_ok=True)
        t = time.monotonic()
        with TemporaryDirectory(dir=out) as temp:
            q = P(temp)
            if speed == 2:
                raw = remap79.remap(src, q / "raw.v", 134, 26, 15, 7, 0)
            else:
                raw = remap81.remap(
                    src,
                    q / "raw.v",
                    -fast if speed else -slow,
                    25,
                    11 if speed else 25,
                    7,
                    3 if speed else 0,
                    cfg["input_slew"],
                    cfg["load"],
                    3 if speed else 0,
                )
            packing = pack(q / "raw.v", q / "packed.v", 3)
            text, pads = holdfix((q / "packed.v").read_text())
            if pads:
                (q / "packed.v").write_text(text)
            sized = size(q / "packed.v", out / "net.v", cfg["load"])
        r = dict(
            kind="composed",
            variant=tag,
            policy=speed,
            stats=stats,
            raw=raw,
            packed=packing,
            hold_pads=pads,
            sized=sized,
            seconds=round(time.monotonic() - t, 6),
        )
        (out / "done.json").write_text(json.dumps(r))
        ret[tag] = r

    for src in sorted(folder.glob("*/reference_nand.v")):
        head, ins, outs, g = cone81.parse(src)
        label = src.parent.name
        dep = max(g.depth[x >> 1] for _, x in outs)
        if dep <= 0:
            continue
        meta = dict(input=str(src), depth=dep)
        submit(src, label + "Area", meta, 0)
        submit(src, label + "Fast", meta, 1)
        gg, o, changes = cone81.rewrite(g, outs, k=9, reach=4, span=13, sides=True, budget=8000)
        if changes.get("changed", 0) or len(gg.edges) < len(g.edges):
            path = dest / (label + "Care.v")
            window80.write_native(path, head, ins, o, gg)
            for i in (0, 2):
                submit(path, label + "Care" + str(i), dict(meta, care=changes), i)
        if dep < 12:
            continue
        hd, ip, graph, pairs = ordered80.read(src)
        names, output = zip(*pairs)
        for block, dual, margin in [
            (1, False, 1),
            (3, True, 1),
            (6, True, 2),
            (12, True, 1),
            (24, False, 1),
        ]:
            if block * 2 >= dep:
                continue
            new, values, stats = ordered80.rewrite(
                graph, output, block, dual, minimum=6, margin=margin
            )
            if not stats["paths"] or not stats["nodes_after"]:
                continue
            if stats["depth_after"] >= dep and stats["nodes_after"] >= stats["nodes_before"]:
                continue
            tag = label + "Tree" + str(block)
            path = dest / (tag + ".v")
            ordered80.emit(path, hd, ip, new, list(zip(names, values)))
            for i in (0, 2, 1):
                submit(path, tag + "P" + str(i), dict(meta, tree=stats), i)
    return ret
