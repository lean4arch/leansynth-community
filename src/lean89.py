"""V89 public entry point. Single-block synthesis from a native NAND image."""

import os
import json

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import lean81
import explore82
import explore84
import explore85
import search89
from semantic80 import Skip
from sdc77 import compile_sdc


def block(src, sdc, out, p, variant, steps=48, *, theorem=None):
    if out.exists():
        raise FileExistsError("Choose an empty output path")
    src = src.resolve()
    old = out / "base81"
    if variant == "no_seeds":
        import lean80
        lean80.block(src, sdc, old, p)
    else:
        lean81.block(src, sdc, old, p)
    name = json.loads((old / "choice.json").read_text())["name"]
    cfg = compile_sdc(sdc, out / "technology", str(p), top="block")["constraints"]
    proposals = ((explore82, "structures82"), (explore84, "structures84"))
    for proposal, store in (() if variant == "no_seeds" else proposals):
        for k in proposal.FAMILIES:
            try:
                proposal.transform(k, src, out / store / k, cfg, (p,))
            except Skip as exc:
                print("SKIP", k, str(exc))
    families = search89.families(variant)
    for k in families:
        explore85.gen(src, out / "structures85" / k, cfg, (p,), k)
    picks, front = search89.scenario(
        out / "work",
        out,
        "block",
        name,
        name,
        (p,),
        sdc,
        search89.load(old / "points.csv"),
        out / "structures82",
        out / "structures84",
        [out / "structures85"],
        variant,
        steps,
        theorem=theorem,
    )
    assert search89.sha(out / "mapped.v") == picks[0]["sha256"]
    print("BLOCK89_DONE", picks[0]["mode"], picks[0]["area"], picks[0]["worst"], len(front))
