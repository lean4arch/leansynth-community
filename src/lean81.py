"""V81 command for generic ASIC mapping and incremental hierarchical optimization."""

from pathlib import Path as P
import json
import lean80
import explore81
import search81
from semantic80 import Skip

PKG = P(__file__).resolve().parent
KINDS = tuple(k for group in explore81.PASSES for k in group)


def block(src, sdc, out, p):
    if out.exists():
        raise FileExistsError("Choose an empty output path")
    src = src.resolve()
    lean80.block(src, sdc, out / "base80", p)
    seed = json.loads((out / "base80/choice.json").read_text())
    search = search81.Search(out, "block", seed["name"], seed["name"], (p,), sdc)
    for row in search81.load(out / "base80/points.csv"):
        search.candidate(row["mode"], row["path"], [p], row)
    root = out / "structures"
    for kind in KINDS:
        try:
            explore81.transform(kind, src, root / (kind + "0"), search.cfg["constraints"], (p,))
        except Skip as exc:
            print("SKIP", kind, str(exc))
    for mode, f in search81.additions(root):
        search.add(mode, f)
    for stage, count in search81.STAGES:
        search.improve(stage, count)
    _, choices, front = search.finish()
    r = choices[0]
    assert search81.sha(out / "mapped.v") == r["sha256"]
    print("BLOCK81_DONE", r["mode"], r["area"], r["worst"], r["hold"], r["drc"], len(front))
