"""Apply certified edits, then check the exact emitted image against its source."""

from collections import Counter
from proof82 import (
    CORNERS,
    GATE,
    Gate,
    WIRE,
    check,
    columns,
    digest,
    evaluate,
    library,
    lru_cache,
    parse,
    read,
    save,
)


FIXED = ("applied.sdc", "timing.params", "args77", "constraints.json")


def emit(part, edits, db):
    byid = {}
    wiremax = int(WIRE.search(part)[1])
    for r in edits:
        payload = b""
        for i, c, args, d in r["new"]:
            payload += Gate(i, c, tuple(args), d).line(db) + b"\n"
            wiremax = max(wiremax, d)
        for index, row in enumerate(r["old"]):
            serial = row[0]
            check(serial not in byid, serial)
            byid[serial] = payload if index == 0 else b""
    pos = 0
    target = bytearray()
    for m in GATE.finditer(part):
        i = int(m[2])
        if i in byid:
            target.extend(part[pos : m.start()])
            target.extend(byid.pop(i))
            pos = m.end() + 1
    check(not byid, ("missing gates", list(byid)[:4]))
    target.extend(part[pos:])
    out, num = WIRE.subn(f"wire [{wiremax}:2] _ls;".encode(), target, count=1)
    check(num == 1, "wire")
    return out
