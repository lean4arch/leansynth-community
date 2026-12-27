"""Per-project technology adapter for the native optimizer and NLDM engine.

The catalog names a physical cell and pin for every internal identifier. Supply
the *same* pin order to the incremental timer, the full STA and the pin/drive
optimizer. Retain Liberty edge capacitances and arc ordering that the compact
mapping database intentionally folds into upper envelopes.
"""

import atexit
from collections import defaultdict, deque
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess

from techlib import LIMIT, _atomic


def _table(t):
    """Lift constant dimensions without adding any slope (native bilinear ABI)."""
    x, y, z = t.x, t.y, t.z
    if len(x) == 1:
        x, z = (0., 1e6), z * 2
    if len(y) == 1:
        y, z = (0., 1e6), tuple(v for v in z for _ in range(2))
    return " ".join(map(str, (len(x), len(y), *x, *y, *z)))


def _arcs(view, target, attrs):
    """Reproduce source order for equal-arrival path ties, including when arcs."""
    arcs = [a for a in view.arcs if a.dst == target]
    if not attrs.get("_related"):
        return arcs
    by_source = defaultdict(deque)
    for arc in arcs:
        by_source[arc.src, arc.sense].append(arc)
    order = []
    for pins, sense in zip(attrs["_related"], attrs["_sense"]):
        for pin in pins.split():
            if sense:
                kind = {"positive_unate": 1, "negative_unate": -1, "non_unate": 0}[sense]
            else:
                # techlib infers the sense from the truth table for unspecified arcs.
                kind = next((a.sense for a in arcs if a.src == pin), None)
            group = by_source[pin, kind]
            if not group:
                raise ValueError("timing arc order does not match library snapshot")
            order.append(group.popleft())
    if len(order) != len(arcs):
        raise ValueError("timing arc count does not match library snapshot")
    return order


def _quantity(attrs, key, default, unit):
    value = attrs.get(key) or attrs.get("_" + key)
    if value is None:
        return default
    result = float(value) * attrs[unit]
    if not math.isfinite(result) or result < 0:
        raise ValueError("invalid pin attribute " + key)
    return result


def _records(ctx, catalog, view, attrs):
    """Emit flat combinational library records, using nominal physical area."""
    for name in sorted(catalog.gates):
        physical = catalog.physical[name]
        cell = ctx.tech.cells[physical]
        data = cell.views[view]
        pins = catalog.pins[name]
        back = {v: p for p, v in pins.items()}
        if len(back) != len(pins) or set(back) != set(cell.inputs) | set(cell.outputs):
            raise ValueError("incomplete physical pin mapping: " + physical)
        inputs = sorted(back[p] for p in cell.inputs)
        outputs = sorted(back[p] for p in cell.outputs)
        yield f"C {name} 0 {len(pins)} {cell.area}"
        for p in outputs:
            y = pins[p]
            yield f"{p} output 1 0 0 {data.max_cap[y]} {data.max_slew[y]}"
        for p in inputs:
            u = pins[p]
            source = attrs.get((view, physical, u), {})
            base = _quantity(source, "capacitance", data.caps[u], "_pf")
            rise = _quantity(source, "rise_capacitance", base, "_pf")
            fall = _quantity(source, "fall_capacitance", base, "_pf")
            limit = _quantity(source, "max_capacitance", 1e6, "_pf")
            slew = _quantity(source, "max_transition", LIMIT, "_ns")
            yield f"{p} input 1 {rise} {fall} {limit} {slew}"
        for p in outputs:
            limit = data.max_fanout[pins[p]]
            if limit < LIMIT:
                yield f"F {p} {limit}"
        for p in outputs:
            y = pins[p]
            for a in _arcs(data, y, attrs.get((view, physical, y), {})):
                tables = (a.rise, a.fall, a.rise_slew, a.fall_slew)
                yield f"A 0 {p} {back[a.src]} {a.sense} " + " ".join(map(_table, tables))
        yield "E"


def _digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(ctx, moves):
    """Cache data files only. The executable comes from the software installation."""
    from cellcontext import attributes, get

    catalog = get()
    root = ctx.cache
    root.mkdir(parents=True, exist_ok=True)
    manifest = root / "ready.json"
    files = ["moves.json", "cells.json", *(c + ".libdata" for c in ctx.corners)]
    # The native database folds some attributes. Include the original files,
    # logical-to-physical namespace and view order in the cache identity too.
    identity = [ctx.tech.digest, list(ctx.views.items()), catalog.physical, catalog.pins,
                catalog.gates, [(k, [_digest(p) for p in ctx.paths[k]]) for k in ctx.paths],
                _digest(Path(__file__)), _digest(Path(__file__).with_name("polish80.py"))]
    key = hashlib.sha256(json.dumps(identity, separators=(",", ":")).encode()).hexdigest()
    with (root / "prepare.lock").open("a") as lock:
        if os.name == "posix":
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)
        if manifest.is_file():
            try:
                record = json.loads(manifest.read_bytes())
                if record["key"] == key and all(
                    _digest(root / f) == record["digests"][f] for f in files
                ):
                    return json.loads((root / "moves.json").read_bytes())
            except (OSError, TypeError, KeyError, ValueError):
                pass
        db = moves()
        attrs = attributes(ctx)
        if set(db) != set(catalog.gates):
            raise ValueError("incompatible cell catalog for drive optimization")
        _atomic(root / "moves.json", json.dumps(db).encode())
        _atomic(root / "cells.json", json.dumps(dict(counts=sorted(db))).encode())
        for corner in ctx.corners:
            lines = _records(ctx, catalog, ctx.views[corner], attrs)
            _atomic(root / (corner + ".libdata"), ("\n".join(lines) + "\n").encode("ascii"))
        digests = {f: _digest(root / f) for f in files}
        _atomic(manifest, json.dumps(dict(key=key, digests=digests)).encode())
        return db


# Workers run one design-period at a time. Reuse only the read-only NLDM
# tables, never an edited graph, slack, net score, or an external STA result.
_process = None
_key = None


@atexit.register
def close():
    global _process, _key
    if _process is not None:
        proc, _process, _key = _process, None, None
        try:
            proc.stdin.close()
        finally:
            proc.stdout.close()
            proc.wait()


def evaluate(ctx, exe, env, net, top, directory):
    global _process, _key
    key = (exe, ctx.cache, ctx.tech.digest, tuple(ctx.corners), Path(env["LS77_TIMING"]).read_bytes())
    fields = [os.path.relpath(net), top, os.path.relpath(directory)]
    if any("\n" in item or "\r" in item for item in fields):
        raise ValueError("newline in timing request")
    if _key != key:
        close()
        _process = subprocess.Popen(
            [exe, "batch", os.path.relpath(ctx.cache), *ctx.corners],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env, text=True,
        )
        _key = key
    try:
        _process.stdin.write("\n".join(fields) + "\n")
        _process.stdin.flush()
        if _process.stdout.readline() != "done\n":
            raise RuntimeError(f"STA failed, see {directory / 'timing.log'}")
    except BaseException:
        close()
        raise
