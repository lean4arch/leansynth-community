"""Public V80 command."""

import csv
import hashlib
import json
import shutil
from pathlib import Path as P
from map80 import one, rank, score, write, pareto
from resub80 import resub

PKG = P(__file__).resolve().parent


def block(src, sdc, out, p):
    if out.exists():
        raise FileExistsError("Use a new output path")
    one(src, out, sdc, p)
    cfg = json.loads((out / "timing/constraints.json").read_text())
    seed = json.loads((out / "choice.json").read_text())
    d = out / "Resub"
    result = resub(out / "mapped.v", d, cfg["constraints"]["load"])
    result["source"] = seed
    (out / "resub.json").write_text(json.dumps(result, indent=2))
    if result["changes"]:
        m = score(d, seed["name"], seed["name"], "check", d / "net.v", out / "timing", cfg)
        alt = dict(seed, mode="Resub", path=str(d / "net.v"))
        alt.update({k: v for k, v in m.items() if k in alt})
        alt["slack"] = round(seed["slack"] + seed["worst"] - alt["worst"], 6)
        with (out / "points.csv").open() as f:
            rows = list(csv.DictReader(f))
        for r in rows:
            for k in ("area", "worst", "period", "hold", "slack"):
                r[k] = float(r[k])
            count = float(r["drc"])
            if count < 0 or not count.is_integer():
                raise ValueError("invalid DRC count")
            r["drc"] = int(count)
        rows.append(alt)
        write(out / "points.csv", rows)
        if pareto(rows):
            write(out / "front.csv", pareto(rows))
        if rank(alt) < rank(seed):
            shutil.copyfile(alt["path"], out / "mapped.v")
            (out / "choice.json").write_text(json.dumps(alt, indent=2))
            write(out / "choices.csv", [alt])
    chosen = json.loads((out / "choice.json").read_text())
    assert chosen["sha256"] == hashlib.sha256((out / "mapped.v").read_bytes()).hexdigest()
    print(
        "BLOCK_DONE", chosen["mode"], chosen["area"], chosen["worst"], chosen["hold"], chosen["drc"]
    )
