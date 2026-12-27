"""Native mapping experiments. Exact same budget SDC across configurations.
Input can be a native reference_nand.v or a lossless nand.txt."""

from pathlib import Path as P
import time
import traceback
import json
from size75 import size
from pack75 import pack
from remap79 import remap
from sdc77 import compile_sdc


def one(item):
    src, d, p, pre, mask, fan, scale, k, packmask, sdc = item
    d = P(d)
    d.mkdir(parents=True, exist_ok=True)
    if (d / "done.json").is_file():
        return
    start = time.monotonic()
    try:
        x = compile_sdc(sdc, d, str(p), top="block")
        v = x["constraints"]
        need = x["period"] - v["in_max"] - v["out_max"] - v["setup"]
        # Gate weights are integer ranking units; no external STA feedback.
        ticks = max(1, round(need * scale))
        z = remap(src, d / "raw.v", -ticks, k, fan, mask, pre)
        m = pack(d / "raw.v", d / "packed.v", packmask)
        s = size(d / "packed.v", d / "net.v", v["load"])
        j = dict(
            source=str(src),
            period=p,
            pre=pre,
            mask=mask,
            fan=fan,
            scale=scale,
            cut_limit=k,
            ticks=ticks,
            raw=z,
            packed=m,
            sized=s,
            seconds=time.monotonic() - start,
        )
        (d / "done.tmp").write_text(json.dumps(j))
        (d / "done.tmp").rename(d / "done.json")
        print("OK", d, z["live"], s["area"], s["unresolved"], round(j["seconds"], 3), flush=True)
    except Exception:
        (d / "failure.log").write_text(traceback.format_exc())
        raise
