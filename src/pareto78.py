"""Native NLDM area/delay fronts from native or phase-cover netlists.
Never consume external tool data."""

from pathlib import Path as P
import subprocess as sp
import os
import json
import csv
import hashlib
import re
from techcontext import active

pkg = P(__file__).resolve().parent


def write(f, rows):
    with P(f).open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)


def compile_lib(out, nets):
    if active is not None:
        import polish80
        import shutil
        polish80.prepare()
        for fn in ["cells.json", *(c + ".libdata" for c in active.corners)]:
            shutil.copyfile(polish80.CACHE / fn, out / fn)
        return
    from pack75 import prefix
    counts = set()
    for f in nets:
        counts.update(re.findall(r"(?m)^\s*(" + re.escape(prefix) + r"\w+)\s+\w+\s*\(",
                                 f.read_text()))
    manifest = out / "cells.json"
    manifest.write_text(json.dumps(dict(counts=sorted(counts))))
    sp.run(["python3", pkg / "timing/lib71.py", pkg, out, manifest], check=True)


def score(w, top, name, tag, net, base, conf):
    env = dict(os.environ, LS77_TIMING=str(base / "timing.params"))
    env.pop("LS70_PERIOD_NS", None)
    z = conf["constraints"]
    offset = z["setup"] + z["out_max"] + z["in_max"]
    d = w / tag
    d.mkdir(exist_ok=True)

    def run(*a):
        with (d / "timing.log").open("a") as log:
            sp.run([pkg / "timing/sta77", *a], stdout=log, stderr=log, check=True, env=env)

    corners = ("ss", "tt", "ff") if active is None else active.corners
    if active is not None and os.getenv("LS_SERIAL_STA") != "1":
        import timingcontext
        timingcontext.evaluate(active, pkg / "timing/sta77", env, net, top, d)
    else:
        build = "tt" if "tt" in corners else corners[0]
        run("build", base / (build + ".libdata"), net, top, d / "dag")
        for c in corners:
            run("check", base / (c + ".libdata"), d / "dag", c, d / c)
    r = dict(name=name, tag=tag, sha256=hashlib.sha256(net.read_bytes()).hexdigest())
    penalty = 0
    for c in corners:
        f = {
            x[0]: x[1:]
            for line in (d / (c + ".summary")).read_text().splitlines()
            if (x := line.split())
        }
        assert int(f["missing"][0]) == int(f["cycles"][0]) == int(f["missing_arcs"][0]) == 0, (
            name,
            tag,
            c,
        )
        assert int(f["output_setup"][0]) > 0 and f["output_setup"] == f["setup"], (name, tag, c)
        r["area"] = round(float(f["area"][0]), 4)
        r[c] = round(conf["period"] - offset - float(f["setup"][3]), 6)
        r[c + "_hold"] = float(f["hold"][3])
        penalty += sum(int(f[k][0]) for k in ("cap", "slew", "fanout"))
    r.update(
        worst=max(r[c] for c in corners),
        hold=min(r[c + "_hold"] for c in corners),
        drc=penalty,
    )
    return r
