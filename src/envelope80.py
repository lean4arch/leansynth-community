"""Timing-budget-specific dual-phase mapping with bounded area-delay envelopes."""

from structure80 import json, time, compile_sdc
from remap80 import remap
from pack75 import pack
from size75 import size
from polish80 import prepare
from drive79 import holdfix


def map_one(args):
    src, d, sdc, p = args
    d.mkdir(exist_ok=True, parents=True)
    t = time.monotonic()
    conf = compile_sdc(sdc, d, str(p), top="block")
    cfg = conf["constraints"]
    left = conf["period"] - sum(cfg[k] for k in ("in_max", "out_max", "setup"))
    ticks = max(1, round(1000 * left))
    raw = remap(src, d / "raw.v", -ticks, 20, 16, 7, 3, cfg["input_slew"], cfg["load"])
    packed = pack(d / "raw.v", d / "packed.v", 3)
    m, pads = holdfix((d / "packed.v").read_text())
    if pads:
        (d / "packed.v").write_text(m)
    sized = size(d / "packed.v", d / "net.v", cfg["load"])
    rec = dict(
        source=str(src),
        period=p,
        ticks=ticks,
        raw=raw,
        packed=packed,
        sized=sized,
        hold_pads=pads,
        seconds=time.monotonic() - t,
    )
    (d / "done.json").write_text(json.dumps(rec))
    print("ENVELOPE", d, sized["area"], round(rec["seconds"], 3), flush=True)
    return rec
