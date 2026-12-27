"""Pure structural proposals. No external timing files or reference results."""

from pathlib import Path as P
import json
import importlib
import hashlib
import time
from semantic80 import Skip


WIDE = {"wide85": (True, True), "wave85": (True, False), "tree85": (False, True)}
SOURCES = (*WIDE, "window85", "chain85", "arith85")


def sha(f):
    return hashlib.sha256(P(f).read_bytes()).hexdigest()


def gen(src, root, cfg, grid, kind):
    assert kind in SOURCES
    mod = importlib.import_module("wide85" if kind in WIDE else kind)
    ident = dict(
        input=sha(src), config=cfg, periods=list(grid), source=sha(mod.__file__), kind=kind
    )
    ident = json.loads(json.dumps(ident))
    if kind in ("wide85", "wave85"):
        ident["mapper"] = sha(P(mod.__file__).parent / "bin/phase85")
    log = root / "summary85.json"
    if log.exists():
        rec = json.loads(log.read_text())
        assert rec["identity"] == ident and all(
            sha(root / k / "net.v") == h for k, h in rec["images"].items()
        ), root
        return rec
    start = time.monotonic()
    cpu = time.process_time()
    root.mkdir(parents=True, exist_ok=True)
    try:
        rows = mod.run(src, root, cfg, grid, *WIDE.get(kind, ()))
        status = "complete"
    except Skip as exc:
        rows = {}
        status = "skip: " + str(exc)
    images = {tag: sha(root / tag / "net.v") for tag in rows}
    assert {p.parent.name for p in root.glob("*/done.json")} == set(rows), (root, images)
    rec = dict(
        identity=ident,
        status=status,
        images=images,
        wall=round(time.monotonic() - start, 5),
        pycpu=round(time.process_time() - cpu, 5),
    )
    log.with_suffix(".tmp").write_text(json.dumps(rec))
    log.with_suffix(".tmp").replace(log)
    print("BUILT", root, status, len(images), rec["wall"], flush=True)
    return rec
