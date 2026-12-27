"""Generate structural candidates. Decisions depend only on logic, technology and constraints."""

import json
import time
from pathlib import Path as P
from semantic80 import Skip
from window80 import write_native
from remap81 import remap
from size75 import size
from pack75 import pack
from polish80 import prepare
from drive79 import holdfix
from tempfile import TemporaryDirectory
import cone81

PASSES = (
    ("wide", "cone"),
    ("logic",),
    ("blend",),
    ("cover",),
    ("split",),
    ("algebra",),
    ("counter",),
    ("look",),
)


def wide(src, root, config, periods):
    head, ins, outs, g = cone81.parse(src)
    count = len(g.edges)
    if count > 62000:
        raise Skip("wide-cut work limit")
    if not g.live(x for _, x in outs):
        raise Skip("no active AND gates")
    load = config["load"]
    slew = config["input_slew"]
    offset = sum(config[k] for k in ("in_max", "out_max", "setup"))
    ticks = sorted(max(1, round(1000 * (x - offset))) for x in periods)
    recipes = [("WideMin", 0, 0, max(ticks), 26), ("WideTime", 3, 3, min(ticks), 10)]
    if count <= 15000:
        recipes += [
            ("WideFlow", 0, 3, 2 * max(ticks), 18),
            ("WideKnee", 3, 2, ticks[len(ticks) // 2], 14),
        ]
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
            packed = pack(t / "raw.v", t / "packed.v", 3)
            text, pads = holdfix((t / "packed.v").read_text())
            if pads:
                (t / "packed.v").write_text(text)
            sized = size(t / "packed.v", t / "net.v", load)
            row = dict(
                kind="wide",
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


def transform(kind, src, d, conf, grid):
    if kind == "look":
        import skip81

        base = d.with_name(d.name.replace("look", "counter", 1))
        results = {}
        for meta in sorted(base.glob("*/done.json")):
            d.mkdir(parents=True, exist_ok=True)
            with TemporaryDirectory(dir=d) as tmp:
                parent = meta.parent
                for tag, row in skip81.run(parent / "net.v", P(tmp), conf["load"]).items():
                    name = parent.name + tag
                    child = d / name
                    child.mkdir(exist_ok=True)
                    for f in ("net.v", "certificate.json", "done.json"):
                        (P(tmp) / tag / f).replace(child / f)
                    results[name] = row
        return results
    if kind == "counter":
        import counter81

        return counter81.run(src, d, conf["load"])
    if kind == "algebra":
        import algebra81

        return algebra81.run(src, d, conf, grid)
    if kind == "split":
        import split81

        return split81.run(src, d, conf, grid)
    if kind == "cover":
        import cover81

        return cover81.run(src, d, conf, grid)
    if kind == "blend":
        import blend81

        return blend81.run(d.with_name(d.name.replace("blend", "logic", 1)), d, conf, grid)
    if kind == "cone":
        return cone81.run(src, d, conf["load"])
    if kind == "wide":
        return wide(src, d, conf, grid)
    if kind == "logic":
        import logic81

        return logic81.run(src, d, conf["load"])
    raise ValueError(kind)
