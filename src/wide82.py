"""Generate structural candidates. Decisions depend only on logic, technology and constraints."""

import json
import time
from pathlib import Path as P
from semantic80 import Skip
from window80 import write_native
from remap82 import remap
from size75 import size
from pack75 import pack
from polish80 import prepare
from drive79 import holdfix
from tempfile import TemporaryDirectory
import cone81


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
    recipes = [("PinArea", 0, 3, max(ticks), 22), ("PinTime", 3, 3, min(ticks), 10)]
    if count <= 26000:
        recipes.extend(
            [("PinMid", 0, 3, ticks[len(ticks) // 2], 16), ("PinFlex", 3, 3, max(ticks), 24)]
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
            packed = pack(t / "raw.v", t / "packed.v", 3)
            text, pads = holdfix((t / "packed.v").read_text())
            if pads:
                (t / "packed.v").write_text(text)
            sized = size(t / "packed.v", t / "net.v", load)
            row = dict(
                kind="multistate",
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
