"""Generate timed and untimed structure alternatives from each native input.
No comparator is read.
"""

from pathlib import Path as P
import concurrent.futures as cf
import json
import os
import time
from sdc77 import compile_sdc
import ordered80
import window80
from semantic79 import Skip

GRID = (8, 12, 16, 20, 32, 64)


def transform(args):
    src, d, kind, load = args
    d.mkdir(exist_ok=True, parents=True)
    start = time.monotonic()
    try:
        results = {"ordered": ordered80, "window": window80}[kind].run(src, d, load)
    except Skip as e:
        print("BOUNDED_SKIP", d, str(e), flush=True)
        return dict(source=str(src), kind=kind, candidates=[], skipped=str(e))
    tags = sorted(results or {})
    print("TRANSFORM", d, ",".join(tags) or "skip", round(time.monotonic() - start, 2), flush=True)
    return dict(source=str(src), kind=kind, candidates=tags, seconds=time.monotonic() - start)
